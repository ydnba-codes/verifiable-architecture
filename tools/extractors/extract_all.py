#!/usr/bin/env python3
"""Unified deterministic extractor CLI.

Merges source-code, Kubernetes and OpenAPI facts into a clean
Architecture-compatible JSON document containing only schema keys.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
from typing import Any, Dict, Iterable, List, Optional, Sequence, Tuple

_THIS_DIR = os.path.dirname(os.path.abspath(__file__))
if _THIS_DIR not in sys.path:
    sys.path.insert(0, _THIS_DIR)

from extract_code import extract_code  # noqa: E402
from extract_k8s import extract_k8s  # noqa: E402
from extract_openapi import extract_openapi  # noqa: E402


def _dedupe_dicts(records: Iterable[Dict[str, Any]], fields: Sequence[str]) -> List[Dict[str, Any]]:
    seen: Dict[Tuple[Any, ...], Dict[str, Any]] = {}
    for record in records:
        key = tuple(record.get(field) for field in fields)
        if key not in seen:
            seen[key] = dict(record)
    return [
        seen[key]
        for key in sorted(seen, key=lambda item: tuple(str(part) for part in item))
    ]


def _merge_ports(*sources: Sequence[Dict[str, Any]]) -> List[Dict[str, Any]]:
    candidates: List[Dict[str, Any]] = []
    for source in sources:
        for record in source:
            if all(k in record for k in ("id", "owner", "direction")):
                candidates.append(
                    {
                        "id": record["id"],
                        "owner": record["owner"],
                        "direction": record["direction"],
                    }
                )
    candidates.sort(key=lambda r: (str(r["id"]), str(r["owner"]), str(r["direction"])))
    by_id: Dict[str, Dict[str, Any]] = {}
    for record in candidates:
        by_id.setdefault(record["id"], record)
    return [by_id[key] for key in sorted(by_id)]


def extract_all(
    repo_dir: str,
    k8s_paths: Optional[Sequence[str]] = None,
    openapi_paths: Optional[Sequence[str]] = None,
    as_of: int = 0,
) -> Tuple[dict, List[dict]]:
    """Extract and merge all available facts.

    Returns ``(architecture_dict, observations_list)``.
    """
    code = extract_code(repo_dir)
    k8s_arch: Dict[str, Any] = {}
    observations: List[dict] = []
    if k8s_paths:
        k8s_arch, observations = extract_k8s(list(k8s_paths), as_of)
    openapi: Dict[str, Any] = {"ports": [], "portContracts": []}
    if openapi_paths:
        openapi = extract_openapi(list(openapi_paths))

    modules = _dedupe_dicts(code.get("modules", []), ("id",))
    module_dependencies = _dedupe_dicts(
        code.get("moduleDependencies", []), ("source", "target")
    )
    module_ids = {record["id"] for record in modules}
    module_dependencies = [
        record
        for record in module_dependencies
        if record["source"] in module_ids and record["target"] in module_ids
    ]

    ports = _merge_ports(code.get("ports", []), openapi.get("ports", []))
    port_ids = {port["id"] for port in ports}
    port_contracts = _dedupe_dicts(openapi.get("portContracts", []), ("port",))
    port_contracts = [
        contract for contract in port_contracts if contract["port"] in port_ids
    ]

    stores = _dedupe_dicts(code.get("stores", []), ("id",))
    store_ids = {store["id"] for store in stores}
    reads = [
        record
        for record in _dedupe_dicts(code.get("reads", []), ("reader", "store"))
        if record["store"] in store_ids
    ]
    writes = [
        record
        for record in _dedupe_dicts(code.get("writes", []), ("writer", "store"))
        if record["store"] in store_ids
    ]

    components = set(code.get("components", []))
    components.update(k8s_arch.get("components", []))
    components.update(port["owner"] for port in ports)
    components.update(record["reader"] for record in reads)
    components.update(record["writer"] for record in writes)
    components.update(
        record["component"] for record in k8s_arch.get("placements", [])
    )
    components.update(
        record["component"] for record in k8s_arch.get("componentArtifacts", [])
    )

    deployment_units = sorted(set(k8s_arch.get("deploymentUnits", [])))
    placements = _dedupe_dicts(k8s_arch.get("placements", []), ("component", "unit"))
    environments = _dedupe_dicts(k8s_arch.get("environments", []), ("id",))
    environment_units = _dedupe_dicts(
        k8s_arch.get("environmentUnits", []), ("unit", "environment")
    )
    failure_domains = _dedupe_dicts(k8s_arch.get("failureDomains", []), ("id",))
    unit_domains = _dedupe_dicts(k8s_arch.get("unitDomains", []), ("unit", "domain"))
    replica_policies = _dedupe_dicts(
        k8s_arch.get("replicaPolicies", []), ("component",)
    )
    component_artifacts = _dedupe_dicts(
        k8s_arch.get("componentArtifacts", []), ("component",)
    )

    architecture = {
        "modelVersion": 1,
        "asOf": int(as_of),
        "components": sorted(components),
        "modules": modules,
        "moduleDependencies": module_dependencies,
        "ports": ports,
        "portContracts": port_contracts,
        "stores": stores,
        "reads": reads,
        "writes": writes,
        "deploymentUnits": deployment_units,
        "placements": placements,
        "environments": environments,
        "environmentUnits": environment_units,
        "failureDomains": failure_domains,
        "unitDomains": unit_domains,
        "replicaPolicies": replica_policies,
        "componentArtifacts": component_artifacts,
    }
    return architecture, observations


def _main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Extract a unified Architecture-compatible JSON document"
    )
    parser.add_argument("--repo", required=True, help="Repository directory to scan")
    parser.add_argument(
        "--k8s",
        action="append",
        default=[],
        help="Kubernetes manifest directory or file (repeatable)",
    )
    parser.add_argument(
        "--openapi",
        action="append",
        default=[],
        help="OpenAPI spec directory or file (repeatable)",
    )
    parser.add_argument("--out", required=True, help="Output architecture JSON path")
    parser.add_argument(
        "--observations-out", help="Output RuntimeObservation JSON array path"
    )
    parser.add_argument(
        "--as-of", type=int, default=0, help="Trusted UNIX timestamp for asOf/collectedAt"
    )
    args = parser.parse_args(argv)

    architecture, observations = extract_all(
        args.repo,
        k8s_paths=args.k8s or None,
        openapi_paths=args.openapi or None,
        as_of=args.as_of,
    )
    with open(args.out, "w", encoding="utf-8") as handle:
        handle.write(json.dumps(architecture, indent=2, sort_keys=True) + "\n")
    if args.observations_out:
        with open(args.observations_out, "w", encoding="utf-8") as handle:
            handle.write(json.dumps(observations, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(_main())
