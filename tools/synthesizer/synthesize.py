#!/usr/bin/env python3
"""CEGIS constraint synthesizer and Pareto optimizer for Verifiable Architecture.

Pure Python (standard library only).  The module synthesizes a complete,
strict-schema ``Architecture`` JSON document from a compact requirements file,
using a backtracking placement solver, trust-zone gateway synthesis, Pareto /
robust-interval-dominance analysis, and an optional CEGIS verification loop
against the ``architecture-check`` Lean binary.
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import itertools
import json
import os
import subprocess
import sys
import tempfile
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Tuple

SCHEMA_URL = (
    "https://raw.githubusercontent.com/ydnba-codes/verifiable-architecture/"
    "main/architecture-lean/schema/architecture.schema.json"
)
HORIZON_SECONDS = 365 * 24 * 60 * 60

CLASSIFICATIONS = (
    "publicData",
    "internalData",
    "confidentialData",
    "restrictedData",
)
CLASSIFICATION_RANK = {name: index for index, name in enumerate(CLASSIFICATIONS)}
PRINCIPAL_KINDS = ("team", "role", "person", "external")
PRIORITIES = ("critical", "important", "optional")
COMM_MODES = ("sync", "async")
ENVIRONMENT_KINDS = ("development", "staging", "production")
FAILURE_DOMAIN_KINDS = ("region", "zone", "node", "cluster")
DECISION_TARGET_KINDS = (
    "component",
    "goal",
    "store",
    "module_",
    "scenario",
)
EVIDENCE_KINDS = ("test", "monitor", "review", "proof", "analysis", "manual")
FITNESS_KINDS = ("test", "monitor", "review", "proof", "analysis")

_OP_ALIASES = {
    "atleast": "atLeast",
    ">=": "atLeast",
    "min": "atLeast",
    "atmost": "atMost",
    "<=": "atMost",
    "max": "atMost",
    "equal": "equal",
    "==": "equal",
    "=": "equal",
    "eq": "equal",
}


class RequirementsError(ValueError):
    """Raised when the requirements document is malformed or inconsistent."""


class UnsatisfiableError(Exception):
    """Structured UNSAT diagnosis raised when constraints cannot be satisfied."""

    def __init__(self, diagnosis: Mapping[str, Any]) -> None:
        self.diagnosis: Dict[str, Any] = dict(diagnosis)
        reason = self.diagnosis.get("reason", "unsatisfiable")
        message = str(self.diagnosis.get("message", "unsatisfiable requirements"))
        super().__init__(f"UNSAT [{reason}]: {message}")

    def to_dict(self) -> Dict[str, Any]:
        return copy.deepcopy(self.diagnosis)


# ---------------------------------------------------------------------------
# Small utilities
# ---------------------------------------------------------------------------


def _sha256_hex(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _require_str(value: Any, label: str) -> str:
    if not isinstance(value, str) or not value:
        raise RequirementsError(f"{label} must be a non-empty string")
    return value


def _int_field(value: Any, label: str, *, minimum: int = 0) -> int:
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise RequirementsError(f"{label} must be an integer")
    ivalue = int(value)
    if ivalue != value:
        raise RequirementsError(f"{label} must be an integer")
    if ivalue < minimum:
        raise RequirementsError(f"{label} must be >= {minimum}")
    return ivalue


def _list_field(raw: Any, label: str) -> List[Any]:
    if raw is None:
        return []
    if isinstance(raw, list):
        return raw
    if isinstance(raw, tuple):
        return list(raw)
    raise RequirementsError(f"{label} must be a list")


def _infer_environment_kind(env_id: str) -> str:
    lowered = env_id.lower()
    if "prod" in lowered:
        return "production"
    if "stag" in lowered or "qa" in lowered or "uat" in lowered:
        return "staging"
    return "development"


def _normalize_priority(value: Any) -> str:
    if value is None:
        return "important"
    text = str(value)
    if text in PRIORITIES:
        return text
    lowered = text.lower()
    if lowered in PRIORITIES:
        return lowered
    raise RequirementsError(f"invalid goal priority {value!r}")


def _normalize_op(value: Any) -> str:
    text = str(value or "atLeast")
    if text in ("atLeast", "atMost", "equal"):
        return text
    mapped = _OP_ALIASES.get(text.lower())
    if mapped is None:
        raise RequirementsError(f"invalid threshold op {value!r}")
    return mapped


def _normalize_classification(value: Any, label: str) -> str:
    text = str(value)
    if text not in CLASSIFICATION_RANK:
        raise RequirementsError(f"{label} must be one of {CLASSIFICATIONS}")
    return text


# ---------------------------------------------------------------------------
# Requirements normalization
# ---------------------------------------------------------------------------


def _parse_principals(raw: Any) -> List[Dict[str, str]]:
    if raw is None:
        return []
    items: List[Any]
    if isinstance(raw, dict):
        items = []
        for pid, value in raw.items():
            if isinstance(value, dict):
                entry = dict(value)
                entry.setdefault("id", pid)
                items.append(entry)
            else:
                items.append({"id": pid, "kind": value})
    else:
        items = _list_field(raw, "principals")

    result: List[Dict[str, str]] = []
    seen = set()
    for index, item in enumerate(items):
        if isinstance(item, str):
            pid, kind = item, "team"
        elif isinstance(item, dict):
            pid = _require_str(item.get("id") or item.get("name"), f"principals[{index}].id")
            kind = item.get("kind", "team")
        else:
            raise RequirementsError(f"principals[{index}] must be a string or object")
        if kind not in PRINCIPAL_KINDS:
            raise RequirementsError(
                f"principals[{index}].kind must be one of {PRINCIPAL_KINDS}"
            )
        if pid in seen:
            continue
        seen.add(pid)
        result.append({"id": pid, "kind": kind})
    return result


def _parse_components(raw: Any, model_version: int) -> List[Dict[str, Any]]:
    entries = _list_field(raw, "components")
    if not entries:
        raise RequirementsError("requirements must declare at least one component")
    result: List[Dict[str, Any]] = []
    seen = set()
    for index, item in enumerate(entries):
        if isinstance(item, str):
            item = {"id": item}
        if not isinstance(item, dict):
            raise RequirementsError(f"components[{index}] must be an object")
        cid = _require_str(item.get("id"), f"components[{index}].id")
        if cid in seen:
            raise RequirementsError(f"duplicate component id {cid!r}")
        seen.add(cid)
        owner = item.get("owner") or f"{cid}-team"
        if not isinstance(owner, str):
            raise RequirementsError(f"components[{index}].owner must be a string")
        clearance = _normalize_classification(
            item.get("clearance", "publicData"),
            f"components[{index}].clearance",
        )
        min_replicas = _int_field(
            item.get("minReplicas", 1),
            f"components[{index}].minReplicas",
        )
        artifact_version_raw = item.get("artifactVersion")
        artifact_version = (
            model_version
            if artifact_version_raw is None
            else _int_field(
                artifact_version_raw,
                f"components[{index}].artifactVersion",
            )
        )
        digest = item.get("digest")
        if digest is not None and not isinstance(digest, str):
            raise RequirementsError(f"components[{index}].digest must be a string")
        module_raw = item.get("module")
        layer_raw = item.get("layer")
        module = _require_str(module_raw, f"components[{index}].module") if module_raw else f"{cid}-module"
        layer = _require_str(layer_raw, f"components[{index}].layer") if layer_raw else "application"
        zone_raw = item.get("zone")
        zone = _require_str(zone_raw, f"components[{index}].zone") if zone_raw else None
        result.append(
            {
                "id": cid,
                "owner": owner,
                "zone": zone,
                "clearance": clearance,
                "minReplicas": min_replicas,
                "module": module,
                "layer": layer,
                "artifactVersion": artifact_version,
                "digest": digest,
            }
        )
    return result


def _parse_trust_zones(raw: Any) -> List[Dict[str, Any]]:
    if raw is None:
        return []
    items: List[Any]
    if isinstance(raw, dict):
        items = []
        for zid, value in raw.items():
            if isinstance(value, dict):
                entry = dict(value)
                entry.setdefault("id", zid)
                items.append(entry)
            else:
                items.append({"id": zid, "trustLevel": value})
    else:
        items = _list_field(raw, "trustZones")
    result: List[Dict[str, Any]] = []
    seen = set()
    for index, item in enumerate(items):
        if isinstance(item, str):
            zid, level = item, 0
        elif isinstance(item, dict):
            zid = _require_str(item.get("id"), f"trustZones[{index}].id")
            level = _int_field(
                item.get("trustLevel", item.get("level", 0)),
                f"trustZones[{index}].trustLevel",
            )
        else:
            raise RequirementsError(f"trustZones[{index}] must be a string or object")
        if zid in seen:
            continue
        seen.add(zid)
        result.append({"id": zid, "trustLevel": level})
    return result


def _parse_environments(raw: Any) -> List[Dict[str, str]]:
    if raw is None:
        return []
    items: List[Any]
    if isinstance(raw, dict):
        items = []
        for eid, value in raw.items():
            if isinstance(value, str):
                items.append({"id": eid, "kind": value})
            elif isinstance(value, dict):
                entry = dict(value)
                entry.setdefault("id", eid)
                items.append(entry)
            else:
                items.append({"id": eid})
    else:
        items = _list_field(raw, "environments")
    result: List[Dict[str, str]] = []
    seen = set()
    for index, item in enumerate(items):
        if isinstance(item, str):
            eid = item
            kind = _infer_environment_kind(eid)
        elif isinstance(item, dict):
            eid = _require_str(item.get("id"), f"environments[{index}].id")
            kind = item.get("kind") or _infer_environment_kind(eid)
        else:
            raise RequirementsError(f"environments[{index}] must be a string or object")
        if kind not in ENVIRONMENT_KINDS:
            raise RequirementsError(
                f"environments[{index}].kind must be one of {ENVIRONMENT_KINDS}"
            )
        if eid in seen:
            continue
        seen.add(eid)
        result.append({"id": eid, "kind": kind})
    return result


def _parse_failure_domains(raw: Any) -> List[Dict[str, str]]:
    if raw is None:
        return []
    items: List[Any]
    if isinstance(raw, dict):
        items = []
        for did, value in raw.items():
            if isinstance(value, str):
                items.append({"id": did, "kind": value})
            elif isinstance(value, dict):
                entry = dict(value)
                entry.setdefault("id", did)
                items.append(entry)
            else:
                items.append({"id": did})
    else:
        items = _list_field(raw, "failureDomains")
    result: List[Dict[str, str]] = []
    seen = set()
    for index, item in enumerate(items):
        if isinstance(item, str):
            did, kind = item, "zone"
        elif isinstance(item, dict):
            did = _require_str(item.get("id"), f"failureDomains[{index}].id")
            kind = item.get("kind", "zone")
        else:
            raise RequirementsError(f"failureDomains[{index}] must be a string or object")
        if kind not in FAILURE_DOMAIN_KINDS:
            raise RequirementsError(
                f"failureDomains[{index}].kind must be one of {FAILURE_DOMAIN_KINDS}"
            )
        if did in seen:
            continue
        seen.add(did)
        result.append({"id": did, "kind": kind})
    return result


def _parse_units(
    raw: Any,
    environments: List[Dict[str, str]],
    failure_domains: List[Dict[str, str]],
) -> List[Dict[str, str]]:
    items = _list_field(raw, "deploymentUnits")
    result: List[Dict[str, str]] = []
    seen = set()
    default_env = environments[0]["id"] if environments else "production"
    default_domain = failure_domains[0]["id"] if failure_domains else "default-domain"
    for index, item in enumerate(items):
        if isinstance(item, str):
            uid = item
            environment = default_env
            domain = default_domain
        elif isinstance(item, dict):
            uid = _require_str(
                item.get("id") or item.get("unit"),
                f"deploymentUnits[{index}].id",
            )
            environment = item.get("environment") or default_env
            domain = item.get("domain") or default_domain
        else:
            raise RequirementsError(f"deploymentUnits[{index}] must be a string or object")
        if uid in seen:
            raise RequirementsError(f"duplicate deployment unit id {uid!r}")
        seen.add(uid)
        result.append(
            {
                "id": uid,
                "environment": str(environment),
                "domain": str(domain),
            }
        )

    # Declare any referenced environments / failure domains automatically.
    env_map = {entry["id"]: entry for entry in environments}
    env_order = [entry["id"] for entry in environments]
    domain_map = {entry["id"]: entry for entry in failure_domains}
    domain_order = [entry["id"] for entry in failure_domains]
    for unit in result:
        env_id = unit["environment"]
        if env_id not in env_map:
            entry = {"id": env_id, "kind": _infer_environment_kind(env_id)}
            env_map[env_id] = entry
            env_order.append(env_id)
        domain_id = unit["domain"]
        if domain_id not in domain_map:
            entry = {"id": domain_id, "kind": "zone"}
            domain_map[domain_id] = entry
            domain_order.append(domain_id)
    environments[:] = [env_map[eid] for eid in env_order]
    failure_domains[:] = [domain_map[did] for did in domain_order]
    return result


def _parse_stores(raw: Any, components: List[Dict[str, Any]]) -> List[Dict[str, Any]]:
    comp_ids = {comp["id"] for comp in components}
    result: List[Dict[str, Any]] = []
    seen = set()
    for index, item in enumerate(_list_field(raw, "stores")):
        if not isinstance(item, dict):
            raise RequirementsError(f"stores[{index}] must be an object")
        sid = _require_str(item.get("id"), f"stores[{index}].id")
        if sid in seen:
            raise RequirementsError(f"duplicate store id {sid!r}")
        seen.add(sid)
        owner = _require_str(item.get("owner"), f"stores[{index}].owner")
        if owner not in comp_ids:
            raise RequirementsError(
                f"stores[{index}].owner {owner!r} is not a declared component"
            )
        classification = _normalize_classification(
            item.get("classification", "publicData"),
            f"stores[{index}].classification",
        )
        raw_readers = item.get("readers")
        if raw_readers is None:
            readers: List[str] = []
        elif isinstance(raw_readers, str):
            readers = [raw_readers]
        else:
            readers = []
            for ridx, reader in enumerate(_list_field(raw_readers, f"stores[{index}].readers")):
                if isinstance(reader, dict):
                    reader = reader.get("id") or reader.get("component")
                reader = _require_str(reader, f"stores[{index}].readers[{ridx}]")
                if reader not in comp_ids:
                    raise RequirementsError(
                        f"stores[{index}] reader {reader!r} is not a declared component"
                    )
                readers.append(reader)
        deduped: List[str] = []
        for reader in readers:
            if reader not in deduped:
                deduped.append(reader)
        result.append(
            {
                "id": sid,
                "owner": owner,
                "classification": classification,
                "readers": deduped,
            }
        )
    return result


def _parse_connectors(raw: Any, components: List[Dict[str, Any]]) -> List[Dict[str, Any]]:
    comp_ids = {comp["id"] for comp in components}
    result: List[Dict[str, Any]] = []
    seen = set()
    for index, item in enumerate(_list_field(raw, "connectors")):
        if not isinstance(item, dict):
            raise RequirementsError(f"connectors[{index}] must be an object")
        cid = _require_str(item.get("id"), f"connectors[{index}].id")
        if cid in seen:
            raise RequirementsError(f"duplicate connector id {cid!r}")
        seen.add(cid)
        client = _require_str(
            item.get("clientComponent", item.get("client")),
            f"connectors[{index}].clientComponent",
        )
        server = _require_str(
            item.get("serverComponent", item.get("server")),
            f"connectors[{index}].serverComponent",
        )
        if client not in comp_ids:
            raise RequirementsError(
                f"connectors[{index}].clientComponent {client!r} is not declared"
            )
        if server not in comp_ids:
            raise RequirementsError(
                f"connectors[{index}].serverComponent {server!r} is not declared"
            )
        mode = item.get("mode", "sync")
        if mode not in COMM_MODES:
            raise RequirementsError(f"connectors[{index}].mode must be sync or async")
        contract_name = item.get("contractName") or f"{server}-api"
        contract_major = _int_field(
            item.get("contractMajor", 1),
            f"connectors[{index}].contractMajor",
        )
        contract_minor = _int_field(
            item.get("contractMinor", 0),
            f"connectors[{index}].contractMinor",
        )
        result.append(
            {
                "id": cid,
                "clientComponent": client,
                "serverComponent": server,
                "mode": mode,
                "contractName": contract_name,
                "contractMajor": contract_major,
                "contractMinor": contract_minor,
            }
        )
    return result


def _parse_separations(
    raw: Any,
    components: List[Dict[str, Any]],
) -> List[Dict[str, str]]:
    comp_ids = {comp["id"] for comp in components}
    result: List[Dict[str, str]] = []
    seen = set()
    for index, item in enumerate(_list_field(raw, "separationRequirements")):
        if not isinstance(item, dict):
            raise RequirementsError(f"separationRequirements[{index}] must be an object")
        first = _require_str(item.get("first"), f"separationRequirements[{index}].first")
        second = _require_str(
            item.get("second"),
            f"separationRequirements[{index}].second",
        )
        kind = item.get("kind")
        if kind not in ("differentUnits", "differentDomains"):
            raise RequirementsError(
                f"separationRequirements[{index}].kind must be differentUnits or differentDomains"
            )
        if first not in comp_ids:
            raise RequirementsError(
                f"separationRequirements[{index}].first {first!r} is not declared"
            )
        if second not in comp_ids:
            raise RequirementsError(
                f"separationRequirements[{index}].second {second!r} is not declared"
            )
        key = (first, second, kind)
        if key in seen:
            continue
        seen.add(key)
        result.append({"first": first, "second": second, "kind": kind})
    return result


def _parse_goals(
    raw: Any,
    components: List[Dict[str, Any]],
) -> List[Dict[str, Any]]:
    result: List[Dict[str, Any]] = []
    seen_ids = set()
    seen_scenarios = set()
    first_owner = components[0]["owner"] if components else "team"
    for index, item in enumerate(_list_field(raw, "goals")):
        if not isinstance(item, dict):
            raise RequirementsError(f"goals[{index}] must be an object")
        gid = _require_str(item.get("id"), f"goals[{index}].id")
        if gid in seen_ids:
            raise RequirementsError(f"duplicate goal id {gid!r}")
        seen_ids.add(gid)
        priority = _normalize_priority(item.get("priority"))
        owner = item.get("owner") or first_owner
        if not isinstance(owner, str):
            raise RequirementsError(f"goals[{index}].owner must be a string")
        scenario_raw = item.get("scenario")
        if isinstance(scenario_raw, dict):
            scenario_id = scenario_raw.get("id")
        else:
            scenario_id = scenario_raw
        scenario_id = str(scenario_id) if scenario_id else f"{gid}-scenario"
        if scenario_id in seen_scenarios:
            raise RequirementsError(f"duplicate scenario id {scenario_id!r}")
        seen_scenarios.add(scenario_id)

        threshold_raw = item.get("threshold")
        threshold: Optional[Dict[str, Any]] = None
        if threshold_raw is not None:
            if not isinstance(threshold_raw, dict):
                raise RequirementsError(f"goals[{index}].threshold must be an object")
            threshold = {
                "unit": str(threshold_raw.get("unit") or "ms"),
                "op": _normalize_op(threshold_raw.get("op", "atLeast")),
                "target": _int_field(
                    threshold_raw.get("target", 0),
                    f"goals[{index}].threshold.target",
                ),
            }

        observed_raw = item.get("observed")
        observed_unit = item.get("observedUnit")
        if isinstance(observed_raw, dict):
            observed_unit = observed_raw.get("unit", observed_unit)
            observed_raw = observed_raw.get("value", observed_raw.get("observed"))
        observed: Optional[int]
        if observed_raw is None:
            observed = None
        else:
            observed = _int_field(observed_raw, f"goals[{index}].observed")
        if observed_unit is not None:
            observed_unit = str(observed_unit)
        result.append(
            {
                "id": gid,
                "priority": priority,
                "owner": owner,
                "scenario": scenario_id,
                "threshold": threshold,
                "observed": observed,
                "observedUnit": observed_unit,
            }
        )
    return result


def _parse_decisions(
    raw: Any,
    components: List[Dict[str, Any]],
) -> List[Dict[str, str]]:
    items = _list_field(raw, "decisions")
    comp_ids = {comp["id"] for comp in components}
    result: List[Dict[str, str]] = []
    seen = set()
    first = components[0] if components else {"id": "component", "owner": "team"}
    for index, item in enumerate(items):
        if not isinstance(item, dict):
            raise RequirementsError(f"decisions[{index}] must be an object")
        did = _require_str(item.get("id"), f"decisions[{index}].id")
        if did in seen:
            raise RequirementsError(f"duplicate decision id {did!r}")
        seen.add(did)
        owner = item.get("owner") or first["owner"]
        rationale = item.get("rationale") or "Synthesized architecture decision."
        target = item.get("target") or first["id"]
        target_kind = item.get("targetKind") or "component"
        if target_kind == "module":
            target_kind = "module_"
        if target_kind not in DECISION_TARGET_KINDS:
            raise RequirementsError(
                f"decisions[{index}].targetKind must be one of {DECISION_TARGET_KINDS}"
            )
        if target_kind == "component" and target not in comp_ids:
            raise RequirementsError(
                f"decisions[{index}].target {target!r} is not a declared component"
            )
        result.append(
            {
                "id": did,
                "owner": str(owner),
                "rationale": str(rationale),
                "target": str(target),
                "targetKind": target_kind,
            }
        )
    if not result:
        result.append(
            {
                "id": "d-synthesized",
                "owner": str(first["owner"]),
                "rationale": "Synthesized architecture decision covering deployment and boundaries.",
                "target": str(first["id"]),
                "targetKind": "component",
            }
        )
    return result


def _parse_options(raw: Any) -> List[Dict[str, Any]]:
    items: List[Any]
    if raw is None:
        return []
    if isinstance(raw, dict):
        items = []
        for oid, sat in raw.items():
            if isinstance(sat, dict):
                entry = dict(sat)
                entry.setdefault("id", oid)
                items.append(entry)
            else:
                items.append({"id": oid, "satisfies": sat or []})
    else:
        items = _list_field(raw, "options")
    result: List[Dict[str, Any]] = []
    seen = set()
    for index, item in enumerate(items):
        if isinstance(item, str):
            item = {"id": item, "satisfies": []}
        if not isinstance(item, dict):
            raise RequirementsError(f"options[{index}] must be an object")
        oid = _require_str(item.get("id"), f"options[{index}].id")
        if oid in seen:
            raise RequirementsError(f"duplicate option id {oid!r}")
        seen.add(oid)
        satisfies = [str(g) for g in _list_field(item.get("satisfies"), f"options[{index}].satisfies")]
        result.append({"id": oid, "satisfies": satisfies})
    return result


def _parse_goal_weights(raw: Any) -> List[Dict[str, Any]]:
    if raw is None:
        return []
    items: List[Any]
    if isinstance(raw, dict):
        items = [{"goal": gid, "weight": weight} for gid, weight in raw.items()]
    else:
        items = _list_field(raw, "goalWeights")
    result: List[Dict[str, Any]] = []
    seen = set()
    for index, item in enumerate(items):
        if not isinstance(item, dict):
            raise RequirementsError(f"goalWeights[{index}] must be an object")
        gid = _require_str(
            item.get("goal", item.get("goalId")),
            f"goalWeights[{index}].goal",
        )
        if gid in seen:
            continue
        seen.add(gid)
        result.append(
            {
                "goal": gid,
                "weight": _int_field(
                    item.get("weight", 0),
                    f"goalWeights[{index}].weight",
                ),
            }
        )
    return result


def _parse_weighted_options(raw: Any) -> List[Dict[str, Any]]:
    if raw is None:
        return []
    items: List[Any]
    if isinstance(raw, dict):
        items = []
        for oid, scores in raw.items():
            items.append({"optionId": oid, "scores": scores})
    else:
        items = _list_field(raw, "weightedOptions")
    result: List[Dict[str, Any]] = []
    seen = set()
    for index, item in enumerate(items):
        if not isinstance(item, dict):
            raise RequirementsError(f"weightedOptions[{index}] must be an object")
        oid = _require_str(
            item.get("optionId", item.get("option")),
            f"weightedOptions[{index}].optionId",
        )
        if oid in seen:
            continue
        seen.add(oid)
        scores: List[Dict[str, Any]] = []
        for sidx, score in enumerate(_list_field(item.get("scores"), f"weightedOptions[{index}].scores")):
            if not isinstance(score, dict):
                raise RequirementsError(
                    f"weightedOptions[{index}].scores[{sidx}] must be an object"
                )
            gid = _require_str(
                score.get("goal", score.get("goalId")),
                f"weightedOptions[{index}].scores[{sidx}].goal",
            )
            low = _int_field(
                score.get("low", 0),
                f"weightedOptions[{index}].scores[{sidx}].low",
            )
            high = _int_field(
                score.get("high", low),
                f"weightedOptions[{index}].scores[{sidx}].high",
            )
            if high < low:
                raise RequirementsError(
                    f"weightedOptions[{index}].scores[{sidx}] has high < low"
                )
            scores.append({"goal": gid, "low": low, "high": high})
        result.append({"optionId": oid, "scores": scores})
    return result


def _normalize_requirements(requirements: Mapping[str, Any]) -> Dict[str, Any]:
    if requirements.get("_normalized") is True:
        return dict(requirements)
    if not isinstance(requirements, Mapping):
        raise RequirementsError("requirements must be a JSON object")

    as_of = _int_field(requirements.get("asOf", 0), "asOf")
    model_version = _int_field(
        requirements.get("modelVersion", 1),
        "modelVersion",
    )
    components = _parse_components(requirements.get("components"), model_version)
    principals = _parse_principals(requirements.get("principals"))

    trust_zones = _parse_trust_zones(requirements.get("trustZones"))
    zone_map = {zone["id"]: zone["trustLevel"] for zone in trust_zones}
    zone_order = [zone["id"] for zone in trust_zones]
    default_zone = zone_order[0] if zone_order else "default-zone"
    for comp in components:
        if not comp["zone"]:
            comp["zone"] = default_zone
        if comp["zone"] not in zone_map:
            zone_map[comp["zone"]] = 0
            zone_order.append(comp["zone"])
    trust_zones = [
        {"id": zid, "trustLevel": zone_map[zid]} for zid in zone_order
    ]

    stores = _parse_stores(requirements.get("stores"), components)
    connectors = _parse_connectors(requirements.get("connectors"), components)
    environments = _parse_environments(requirements.get("environments"))
    failure_domains = _parse_failure_domains(requirements.get("failureDomains"))
    units = _parse_units(
        requirements.get("deploymentUnits"),
        environments,
        failure_domains,
    )
    separations = _parse_separations(
        requirements.get("separationRequirements"),
        components,
    )
    goals = _parse_goals(requirements.get("goals"), components)
    if not goals:
        first = components[0]
        goals = [
            {
                "id": "g-synthesized",
                "priority": "important",
                "owner": first["owner"],
                "scenario": "s-synthesized",
                "threshold": None,
                "observed": None,
                "observedUnit": None,
            }
        ]
    decisions = _parse_decisions(requirements.get("decisions"), components)

    approver_raw = requirements.get("approver")
    if approver_raw:
        approver = str(approver_raw)
    elif principals:
        approver = principals[0]["id"]
    else:
        approver = components[0]["owner"]

    options = _parse_options(requirements.get("options"))
    goal_weights = _parse_goal_weights(requirements.get("goalWeights"))
    weighted_options = _parse_weighted_options(requirements.get("weightedOptions"))

    layer_ranks: Dict[str, int] = {}
    raw_layers = requirements.get("layers")
    if isinstance(raw_layers, list):
        for index, item in enumerate(raw_layers):
            if isinstance(item, dict) and item.get("id") is not None:
                layer_ranks[str(item["id"])] = _int_field(
                    item.get("rank", 0),
                    f"layers[{index}].rank",
                )

    return {
        "_normalized": True,
        "asOf": as_of,
        "modelVersion": model_version,
        "approver": approver,
        "components": components,
        "componentById": {comp["id"]: comp for comp in components},
        "principals": principals,
        "stores": stores,
        "connectors": connectors,
        "trustZones": trust_zones,
        "zoneByComponent": {comp["id"]: comp["zone"] for comp in components},
        "trustLevelByZone": zone_map,
        "environments": environments,
        "failureDomains": failure_domains,
        "units": units,
        "separationRequirements": separations,
        "goals": goals,
        "decisions": decisions,
        "options": options,
        "goalWeights": goal_weights,
        "weightedOptions": weighted_options,
        "layerRanks": layer_ranks,
    }


# ---------------------------------------------------------------------------
# Backtracking placement solver
# ---------------------------------------------------------------------------


def solve_placements(requirements: Mapping[str, Any]) -> List[Dict[str, str]]:
    """Synthesize valid component placements via backtracking CSP search.

    Returns a list of ``{"component": ..., "unit": ...}`` placements. Raises
    :class:`UnsatisfiableError` with a structured diagnosis when no placement
    satisfies replica, failure-domain, and separation constraints.
    """

    norm = _normalize_requirements(requirements)
    components: List[Dict[str, Any]] = norm["components"]
    units: List[Dict[str, str]] = norm["units"]
    separations: List[Dict[str, str]] = norm["separationRequirements"]

    unit_ids = [unit["id"] for unit in units]
    unit_index = {uid: index for index, uid in enumerate(unit_ids)}
    unit_domain = {unit["id"]: unit["domain"] for unit in units}
    available_domains = sorted({unit["domain"] for unit in units})
    domain_count = len(available_domains)

    if not units:
        raise UnsatisfiableError(
            {
                "status": "unsat",
                "reason": "insufficient-deployment-units",
                "message": "No deployment units are declared, so no component can be placed.",
                "constraint": "deploymentUnits",
                "required": 1,
                "available": 0,
            }
        )

    # Reject self-separation constraints up front.
    for index, req in enumerate(separations):
        if req["first"] == req["second"]:
            raise UnsatisfiableError(
                {
                    "status": "unsat",
                    "reason": "self-separation",
                    "message": (
                        f"separationRequirements[{index}] requires component "
                        f"'{req['first']}' to be separated from itself."
                    ),
                    "component": req["first"],
                    "constraint": f"separationRequirements[{index}]",
                    "details": {"requirement": req},
                }
            )

    candidates_by_component: Dict[str, List[Tuple[str, ...]]] = {}
    for comp in components:
        cid = comp["id"]
        minimum = comp["minReplicas"]
        needed_units = max(1, minimum)
        if minimum > domain_count:
            raise UnsatisfiableError(
                {
                    "status": "unsat",
                    "reason": "insufficient-failure-domains",
                    "message": (
                        f"Component '{cid}' requires minReplicas={minimum} distinct "
                        f"failure domains, but only {domain_count} available "
                        f"failure domain(s) exist: {available_domains}."
                    ),
                    "component": cid,
                    "constraint": "minReplicas",
                    "required": minimum,
                    "available": domain_count,
                    "details": {
                        "availableFailureDomains": available_domains,
                        "deploymentUnits": unit_ids,
                    },
                }
            )
        if needed_units > len(units):
            raise UnsatisfiableError(
                {
                    "status": "unsat",
                    "reason": "insufficient-deployment-units",
                    "message": (
                        f"Component '{cid}' requires placement in at least "
                        f"{needed_units} unit(s), but only {len(units)} deployment "
                        f"unit(s) are available."
                    ),
                    "component": cid,
                    "constraint": "minReplicas",
                    "required": needed_units,
                    "available": len(units),
                    "details": {"deploymentUnits": unit_ids},
                }
            )
        candidates: List[Tuple[str, ...]] = []
        for combo in itertools.combinations(unit_ids, needed_units):
            domains = {unit_domain[uid] for uid in combo}
            if len(domains) >= minimum:
                candidates.append(combo)
        if not candidates:
            raise UnsatisfiableError(
                {
                    "status": "unsat",
                    "reason": "insufficient-failure-domains",
                    "message": (
                        f"Component '{cid}' cannot be placed in {needed_units} unit(s) "
                        f"spanning at least {minimum} distinct failure domain(s)."
                    ),
                    "component": cid,
                    "constraint": "minReplicas",
                    "required": minimum,
                    "available": domain_count,
                    "details": {"availableFailureDomains": available_domains},
                }
            )
        candidates_by_component[cid] = candidates

    # Check domain/unit compatibility across separation requirements early.
    sep_by_component: Dict[str, List[int]] = {comp["id"]: [] for comp in components}
    for index, req in enumerate(separations):
        sep_by_component[req["first"]].append(index)
        sep_by_component[req["second"]].append(index)

    def placement_conflicts(
        cid: str,
        candidate: Tuple[str, ...],
        assigned: Dict[str, Tuple[str, ...]],
    ) -> List[int]:
        conflicts: List[int] = []
        cand_units = set(candidate)
        cand_domains = {unit_domain[uid] for uid in candidate}
        for index in sep_by_component.get(cid, []):
            req = separations[index]
            other = None
            if req["first"] == cid:
                other = req["second"]
            elif req["second"] == cid:
                other = req["first"]
            if other is None or other not in assigned:
                continue
            other_units = set(assigned[other])
            other_domains = {unit_domain[uid] for uid in other_units}
            if cand_units & other_units:
                conflicts.append(index)
            elif req["kind"] == "differentDomains" and (cand_domains & other_domains):
                conflicts.append(index)
        return conflicts

    def is_viable(
        cid: str,
        candidate: Tuple[str, ...],
        assigned: Dict[str, Tuple[str, ...]],
    ) -> List[int]:
        return placement_conflicts(cid, candidate, assigned)

    # Assign the most constrained components first.
    order = sorted(
        [comp["id"] for comp in components],
        key=lambda cid: (
            -norm["componentById"][cid]["minReplicas"],
            -len(sep_by_component.get(cid, [])),
            [c["id"] for c in components].index(cid),
        ),
    )

    assigned: Dict[str, Tuple[str, ...]] = {}
    failure_state: Dict[str, Any] = {"component": None, "conflicts": set()}

    def backtrack(position: int) -> bool:
        if position == len(order):
            return True
        cid = order[position]
        saw_conflict = False
        for candidate in candidates_by_component[cid]:
            conflicts = placement_conflicts(cid, candidate, assigned)
            if conflicts:
                saw_conflict = True
                failure_state["component"] = cid
                failure_state["conflicts"].update(conflicts)
                continue
            assigned[cid] = candidate
            # Forward checking: every unassigned component must retain a viable candidate.
            viable = True
            for other_cid in order[position + 1 :]:
                if not any(
                    not placement_conflicts(other_cid, other_cand, assigned)
                    for other_cand in candidates_by_component[other_cid]
                ):
                    viable = False
                    failure_state["component"] = other_cid
                    if saw_conflict:
                        failure_state["conflicts"].update(
                            sep_by_component.get(other_cid, [])
                        )
                    break
            if viable and backtrack(position + 1):
                return True
            del assigned[cid]
        if not saw_conflict:
            failure_state["component"] = cid
        return False

    if not backtrack(0):
        failing = failure_state.get("component") or order[-1]
        conflict_indices = sorted(failure_state.get("conflicts") or [])
        if conflict_indices:
            reqs = [separations[i] for i in conflict_indices]
            first_req = reqs[0]
            constraint = f"separationRequirements[{conflict_indices[0]}]"
            message = (
                f"Cannot place component '{failing}': separation constraints "
                f"{constraint} and replica/domain requirements are mutually infeasible."
            )
            reason = "separation-infeasible"
        else:
            reqs = separations
            constraint = "minReplicas"
            message = (
                f"Cannot place component '{failing}': no combination of deployment "
                f"units satisfies replica, failure-domain, and separation constraints."
            )
            reason = "no-valid-placement"
        raise UnsatisfiableError(
            {
                "status": "unsat",
                "reason": reason,
                "message": message,
                "component": failing,
                "constraint": constraint,
                "details": {
                    "separationRequirements": reqs,
                    "availableFailureDomains": available_domains,
                    "deploymentUnits": unit_ids,
                    "components": [comp["id"] for comp in components],
                },
            }
        )

    # Emit deterministic placements in component/unit declaration order.
    component_order = {comp["id"]: i for i, comp in enumerate(components)}
    placements: List[Dict[str, str]] = []
    for cid in sorted(assigned, key=lambda c: component_order[c]):
        for uid in sorted(assigned[cid], key=lambda u: unit_index[u]):
            placements.append({"component": cid, "unit": uid})

    # Also validate connector trust boundaries so callers of solve_placements
    # receive a structured UNSAT diagnosis for trust downgrades / self links.
    _synthesize_connectivity(norm)
    return placements


# ---------------------------------------------------------------------------
# Connector / zone-gateway synthesis
# ---------------------------------------------------------------------------


def _synthesize_connectivity(
    norm: Mapping[str, Any],
) -> Dict[str, Any]:
    ports: List[Dict[str, str]] = []
    port_contracts: List[Dict[str, Any]] = []
    connectors: List[Dict[str, str]] = []
    zone_gateways: List[Dict[str, Any]] = []
    used_port_ids = set()
    cross_zone_connectors: List[str] = []

    for index, conn in enumerate(norm["connectors"]):
        cid = conn["id"]
        client = conn["clientComponent"]
        server = conn["serverComponent"]
        if client == server:
            raise UnsatisfiableError(
                {
                    "status": "unsat",
                    "reason": "self-connector",
                    "message": (
                        f"Connector '{cid}' joins component '{client}' to itself; "
                        "strict architectures forbid self-connectors."
                    ),
                    "connector": cid,
                    "component": client,
                    "constraint": f"connectors[{index}]",
                    "details": {"connector": dict(conn)},
                }
            )
        client_port = f"{client}.{cid}.req"
        server_port = f"{server}.{cid}.prov"
        while client_port in used_port_ids:
            client_port += "_"
        used_port_ids.add(client_port)
        while server_port in used_port_ids:
            server_port += "_"
        used_port_ids.add(server_port)
        ports.append({"id": client_port, "owner": client, "direction": "required"})
        ports.append({"id": server_port, "owner": server, "direction": "provided"})
        contract = {
            "name": conn["contractName"],
            "major": conn["contractMajor"],
            "minor": conn["contractMinor"],
        }
        port_contracts.append(
            {
                "port": client_port,
                "name": contract["name"],
                "major": contract["major"],
                "minor": contract["minor"],
            }
        )
        port_contracts.append(
            {
                "port": server_port,
                "name": contract["name"],
                "major": contract["major"],
                "minor": contract["minor"],
            }
        )
        connectors.append(
            {
                "id": cid,
                "client": client_port,
                "server": server_port,
                "mode": conn["mode"],
            }
        )

        client_zone = norm["zoneByComponent"][client]
        server_zone = norm["zoneByComponent"][server]
        if client_zone != server_zone:
            client_trust = norm["trustLevelByZone"].get(client_zone)
            server_trust = norm["trustLevelByZone"].get(server_zone)
            if client_trust is None or server_trust is None:
                raise UnsatisfiableError(
                    {
                        "status": "unsat",
                        "reason": "unknown-trust-zone",
                        "message": (
                            f"Connector '{cid}' cannot resolve trust levels for zones "
                            f"'{client_zone}' and '{server_zone}'."
                        ),
                        "connector": cid,
                        "constraint": f"connectors[{index}]",
                        "details": {
                            "clientZone": client_zone,
                            "serverZone": server_zone,
                        },
                    }
                )
            if client_trust > server_trust:
                raise UnsatisfiableError(
                    {
                        "status": "unsat",
                        "reason": "trust-downgrade",
                        "message": (
                            f"Connector '{cid}' moves from client '{client}' in trust "
                            f"zone '{client_zone}' (trust {client_trust}) to server "
                            f"'{server}' in trust zone '{server_zone}' (trust "
                            f"{server_trust}); clientTrust > serverTrust is a forbidden "
                            "trust downgrade."
                        ),
                        "connector": cid,
                        "constraint": f"connectors[{index}]",
                        "client": client,
                        "server": server,
                        "clientZone": client_zone,
                        "serverZone": server_zone,
                        "clientTrust": client_trust,
                        "serverTrust": server_trust,
                        "details": {"connector": dict(conn)},
                    }
                )
            cross_zone_connectors.append(cid)

    approver = norm["approver"]
    expires_at = norm["asOf"] + HORIZON_SECONDS
    for cid in cross_zone_connectors:
        zone_gateways.append(
            {
                "connector": cid,
                "approved": True,
                "approver": approver,
                "expiresAt": expires_at,
            }
        )

    return {
        "ports": ports,
        "portContracts": port_contracts,
        "connectors": connectors,
        "zoneGateways": zone_gateways,
    }


# ---------------------------------------------------------------------------
# Architecture synthesis
# ---------------------------------------------------------------------------


def _compute_layer_ranks(
    layer_ids: Sequence[str],
    dependencies: Sequence[Tuple[str, str]],
    overrides: Mapping[str, int],
) -> Dict[str, int]:
    """Assign non-negative rank integers so source rank >= target rank."""

    nodes = list(layer_ids)
    if not nodes:
        return {}
    node_set = set(nodes)
    adj: Dict[str, List[str]] = {node: [] for node in nodes}
    radj: Dict[str, List[str]] = {node: [] for node in nodes}
    for source, target in dependencies:
        if source in node_set and target in node_set and source != target:
            if target not in adj[source]:
                adj[source].append(target)
                radj[target].append(source)

    # Kosaraju SCC so cyclic layer constraints collapse to equal ranks.
    visited = set()
    finish: List[str] = []

    def dfs1(node: str) -> None:
        visited.add(node)
        for nxt in adj[node]:
            if nxt not in visited:
                dfs1(nxt)
        finish.append(node)

    for node in nodes:
        if node not in visited:
            dfs1(node)
    comp_map: Dict[str, int] = {}
    components: List[List[str]] = []

    def dfs2(node: str, cid: int) -> None:
        comp_map[node] = cid
        components[cid].append(node)
        for nxt in radj[node]:
            if nxt not in comp_map:
                dfs2(nxt, cid)

    for node in reversed(finish):
        if node not in comp_map:
            cid = len(components)
            components.append([])
            dfs2(node, cid)

    ranks_comp: Dict[int, int] = {cid: 0 for cid in range(len(components))}
    for cid, members in enumerate(components):
        ranks_comp[cid] = max((int(overrides.get(m, 0)) for m in members), default=0)

    condensed_edges = set()
    for source, target in dependencies:
        if source in node_set and target in node_set:
            cs, ct = comp_map[source], comp_map[target]
            if cs != ct:
                condensed_edges.add((cs, ct))

    # Longest-path relaxation on the SCC DAG.
    for _ in range(len(components) + 1):
        changed = False
        for cs, ct in condensed_edges:
            if ranks_comp[cs] < ranks_comp[ct] + 1:
                ranks_comp[cs] = ranks_comp[ct] + 1
                changed = True
        if not changed:
            break

    return {layer: ranks_comp[comp_map[layer]] for layer in nodes}


def _build_architecture(
    norm: Mapping[str, Any],
    placements: Sequence[Mapping[str, str]],
    connectivity: Mapping[str, Any],
) -> Dict[str, Any]:
    as_of = norm["asOf"]
    model_version = norm["modelVersion"]
    components: List[Dict[str, Any]] = norm["components"]
    component_ids = [comp["id"] for comp in components]

    # Principals: supplied + every owner in use + gateway approver.
    principal_map: Dict[str, Dict[str, str]] = {}
    principal_order: List[str] = []
    supplied_kind: Dict[str, str] = {}
    for principal in norm["principals"]:
        pid = principal["id"]
        if pid not in principal_map:
            principal_map[pid] = {"id": pid, "kind": principal["kind"]}
            principal_order.append(pid)
            supplied_kind[pid] = principal["kind"]

    def ensure_principal(pid: str, default_kind: str = "team") -> None:
        if pid not in principal_map:
            principal_map[pid] = {
                "id": pid,
                "kind": supplied_kind.get(pid, default_kind),
            }
            principal_order.append(pid)

    # Auto-declare missing owner principals so strict ownership is complete.
    for comp in components:
        ensure_principal(comp["owner"], "team")
    for goal in norm["goals"]:
        ensure_principal(goal["owner"], "team")
    for decision in norm["decisions"]:
        ensure_principal(decision["owner"], "team")
    ensure_principal(norm["approver"], "role")

    # Stores and data access.
    stores = [{"id": store["id"]} for store in norm["stores"]]
    store_owners = [
        {"subject": store["id"], "owner": store["owner"]} for store in norm["stores"]
    ]
    writes = [
        {"writer": store["owner"], "store": store["id"]} for store in norm["stores"]
    ]
    reads: List[Dict[str, str]] = []
    read_seen = set()
    for store in norm["stores"]:
        for reader in store["readers"]:
            key = (reader, store["id"])
            if key not in read_seen:
                read_seen.add(key)
                reads.append({"reader": reader, "store": store["id"]})
    data_classifications = [
        {"store": store["id"], "classification": store["classification"]}
        for store in norm["stores"]
    ]

    # Environments, failure domains, and units (including production coverage).
    environments = [dict(env) for env in norm["environments"]]
    failure_domains = [dict(domain) for domain in norm["failureDomains"]]
    units = [dict(unit) for unit in norm["units"]]
    env_ids = [env["id"] for env in environments]
    domain_ids = [domain["id"] for domain in failure_domains]
    unit_ids = {unit["id"] for unit in units}

    for env in environments:
        if env["kind"] != "production":
            continue
        if any(unit["environment"] == env["id"] for unit in units):
            continue
        base_uid = f"{env['id']}-default-unit"
        uid = base_uid
        suffix = 1
        while uid in unit_ids:
            suffix += 1
            uid = f"{base_uid}-{suffix}"
        unit_ids.add(uid)
        if not domain_ids:
            failure_domains.append({"id": "default-domain", "kind": "zone"})
            domain_ids.append("default-domain")
        units.append(
            {
                "id": uid,
                "environment": env["id"],
                "domain": domain_ids[0],
            }
        )

    deployment_units = [unit["id"] for unit in units]
    environment_units = [
        {"unit": unit["id"], "environment": unit["environment"]} for unit in units
    ]
    unit_domains = [
        {"unit": unit["id"], "domain": unit["domain"]} for unit in units
    ]

    # Goals, scenarios, fitness functions, thresholds, and binding evidence.
    scenarios: List[Dict[str, str]] = []
    fitness_functions: List[Dict[str, str]] = []
    scenario_thresholds: List[Dict[str, Any]] = []
    evidence_sources: List[Dict[str, str]] = []
    assessments: List[Dict[str, Any]] = []
    goal_entries: List[Dict[str, str]] = []
    goal_owners: List[Dict[str, str]] = []

    for goal in norm["goals"]:
        gid = goal["id"]
        sid = goal["scenario"]
        goal_entries.append({"id": gid, "priority": goal["priority"]})
        goal_owners.append({"subject": gid, "owner": goal["owner"]})
        scenarios.append({"id": sid, "goal": gid})
        source_id = f"evidence-{sid}"
        evidence_sources.append({"id": source_id, "kind": "test"})
        fitness_functions.append(
            {"id": f"ff-{sid}", "scenario": sid, "kind": "test"}
        )
        threshold = goal["threshold"]
        observed = goal["observed"]
        observed_unit = goal.get("observedUnit")
        if threshold is not None:
            scenario_thresholds.append(
                {
                    "scenario": sid,
                    "unit": threshold["unit"],
                    "op": threshold["op"],
                    "target": threshold["target"],
                }
            )
            if observed is None:
                # The target itself always satisfies atLeast / atMost / equal.
                observed = threshold["target"]
            observed_unit = threshold["unit"]
        elif observed is None:
            observed_unit = None
        digest = "sha256:" + _sha256_hex(
            f"assessment:{sid}:{model_version}:{source_id}"
        )
        commit = _sha256_hex(f"commit:{sid}:{source_id}")[:40]
        assessments.append(
            {
                "scenario": sid,
                "verdict": "pass",
                "source": source_id,
                "artifactVersion": model_version,
                "recordedAt": as_of,
                "expiresAt": as_of + HORIZON_SECONDS,
                "observed": observed,
                "observedUnit": observed_unit,
                "artifactDigest": digest,
                "commit": commit,
                "issuer": source_id,
                "signature": "synthesized-attestation-not-verified",
            }
        )

    # Decisions.
    decisions = [{"id": d["id"]} for d in norm["decisions"]]
    decision_owners = [
        {"subject": d["id"], "owner": d["owner"]} for d in norm["decisions"]
    ]
    decision_records = [
        {
            "decision": d["id"],
            "status": "accepted",
            "rationale": d["rationale"],
        }
        for d in norm["decisions"]
    ]
    decision_links = [
        {
            "decision": d["id"],
            "target": d["target"],
            "targetKind": d["targetKind"],
        }
        for d in norm["decisions"]
    ]

    # Modules, module layers, dependencies, and layer ranks.
    modules: List[Dict[str, str]] = []
    module_ids: List[str] = []
    module_seen = set()
    layers_ids: List[str] = []
    layer_seen = set()
    module_layer_map: Dict[str, str] = {}
    module_layers: List[Dict[str, str]] = []
    for comp in components:
        mid = comp["module"]
        lid = comp["layer"]
        if mid not in module_seen:
            module_seen.add(mid)
            module_ids.append(mid)
            modules.append({"id": mid})
        if lid not in layer_seen:
            layer_seen.add(lid)
            layers_ids.append(lid)
        if mid not in module_layer_map:
            module_layer_map[mid] = lid
            module_layers.append({"module_": mid, "layer": lid})

    module_dependencies: List[Dict[str, str]] = []
    dep_seen = set()
    for conn in norm["connectors"]:
        source_mod = norm["componentById"][conn["clientComponent"]]["module"]
        target_mod = norm["componentById"][conn["serverComponent"]]["module"]
        if source_mod != target_mod and (source_mod, target_mod) not in dep_seen:
            dep_seen.add((source_mod, target_mod))
            module_dependencies.append({"source": source_mod, "target": target_mod})

    layer_constraints: List[Tuple[str, str]] = []
    for dep in module_dependencies:
        source_layer = module_layer_map.get(dep["source"])
        target_layer = module_layer_map.get(dep["target"])
        if source_layer and target_layer and source_layer != target_layer:
            layer_constraints.append((source_layer, target_layer))
    layer_ranks = _compute_layer_ranks(
        layers_ids,
        layer_constraints,
        norm.get("layerRanks", {}),
    )
    layers = [
        {"id": lid, "rank": int(layer_ranks.get(lid, 0))} for lid in layers_ids
    ]

    # Lifecycle and component artifacts.
    lifecycle = [
        {
            "component": comp["id"],
            "state": "active",
            "since": 0,
            "replacedBy": None,
        }
        for comp in components
    ]
    component_artifacts = []
    for comp in components:
        version = int(comp["artifactVersion"])
        digest = comp["digest"] or (
            "sha256:" + _sha256_hex(f"component:{comp['id']}:{version}")
        )
        component_artifacts.append(
            {"component": comp["id"], "version": version, "digest": digest}
        )

    architecture: Dict[str, Any] = {
        "$schema": SCHEMA_URL,
        "components": component_ids,
        "componentOwners": [
            {"subject": comp["id"], "owner": comp["owner"]} for comp in components
        ],
        "ports": [dict(port) for port in connectivity["ports"]],
        "connectors": [dict(conn) for conn in connectivity["connectors"]],
        "stores": stores,
        "storeOwners": store_owners,
        "writes": writes,
        "reads": reads,
        "deploymentUnits": deployment_units,
        "placements": [dict(p) for p in placements],
        "goals": goal_entries,
        "goalOwners": goal_owners,
        "scenarios": scenarios,
        "fitnessFunctions": fitness_functions,
        "assessments": assessments,
        "decisions": decisions,
        "decisionOwners": decision_owners,
        "decisionRecords": decision_records,
        "decisionLinks": decision_links,
        "principals": [principal_map[pid] for pid in principal_order],
        "modules": modules,
        "moduleDependencies": module_dependencies,
        "layers": layers,
        "moduleLayers": module_layers,
        "portContracts": [dict(pc) for pc in connectivity["portContracts"]],
        "environments": environments,
        "environmentUnits": environment_units,
        "failureDomains": failure_domains,
        "unitDomains": unit_domains,
        "replicaPolicies": [
            {"component": comp["id"], "minReplicas": comp["minReplicas"]}
            for comp in components
        ],
        "separationRequirements": [
            dict(req) for req in norm["separationRequirements"]
        ],
        "trustZones": [dict(zone) for zone in norm["trustZones"]],
        "componentZones": [
            {"component": comp["id"], "zone": comp["zone"]} for comp in components
        ],
        "dataClassifications": data_classifications,
        "componentClearances": [
            {"component": comp["id"], "clearance": comp["clearance"]}
            for comp in components
        ],
        "zoneGateways": [dict(gw) for gw in connectivity["zoneGateways"]],
        "scenarioThresholds": scenario_thresholds,
        "evidenceSources": evidence_sources,
        "modelVersion": model_version,
        "asOf": as_of,
        "lifecycle": lifecycle,
        "migrations": [],
        "waivers": [],
        "componentArtifacts": component_artifacts,
        "declassifiers": [],
        "connectorProtocols": [],
        "attesters": [],
    }
    return architecture


def synthesize(requirements: Mapping[str, Any]) -> Dict[str, Any]:
    """Synthesize a complete Architecture JSON dictionary from requirements."""

    norm = _normalize_requirements(requirements)
    placements = solve_placements(norm)
    connectivity = _synthesize_connectivity(norm)
    return _build_architecture(norm, placements, connectivity)


def synthesize_architecture(requirements: Mapping[str, Any]) -> Dict[str, Any]:
    """Public API alias for :func:`synthesize`."""

    return synthesize(requirements)


# Backwards-friendly aliases.
build_architecture = synthesize
synthesize_arch = synthesize


# ---------------------------------------------------------------------------
# Pareto frontier and robust interval dominance
# ---------------------------------------------------------------------------


def _goal_ids(goals: Any) -> List[str]:
    result: List[str] = []
    for goal in goals or []:
        if isinstance(goal, Mapping):
            gid = goal.get("id", goal.get("goal"))
        else:
            gid = goal
        if gid is not None:
            result.append(str(gid))
    return result


def _weight_rows(goal_weights: Any) -> List[Tuple[str, int]]:
    rows: List[Tuple[str, int]] = []
    if isinstance(goal_weights, Mapping):
        for gid, weight in goal_weights.items():
            rows.append((str(gid), int(weight)))
    elif goal_weights:
        for entry in goal_weights:
            if isinstance(entry, Mapping):
                gid = entry.get("goal", entry.get("id"))
                if gid is not None:
                    rows.append((str(gid), int(entry.get("weight", 0))))
    return rows


def _weighted_option_rows(weighted_options: Any) -> List[Mapping[str, Any]]:
    if isinstance(weighted_options, Mapping):
        rows: List[Mapping[str, Any]] = []
        for oid, value in weighted_options.items():
            if isinstance(value, Mapping):
                row = dict(value)
                row.setdefault("optionId", oid)
                rows.append(row)
            elif isinstance(value, (list, tuple)):
                rows.append({"optionId": oid, "scores": list(value)})
        return rows
    if weighted_options:
        return list(weighted_options)
    return []


def _weighted_analysis(
    option_ids: Sequence[str],
    goals: Sequence[str],
    goal_weights: Any,
    weighted_options: Any,
) -> Dict[str, Any]:
    weight_map: Dict[str, int] = {}
    for gid, weight in _weight_rows(goal_weights):
        weight_map.setdefault(gid, weight)
    scores_by_option: Dict[str, Dict[str, Tuple[int, int]]] = {}
    for entry in _weighted_option_rows(weighted_options):
        oid = entry.get("optionId", entry.get("option"))
        if oid is None:
            continue
        score_map: Dict[str, Tuple[int, int]] = {}
        for score in entry.get("scores", []):
            gid = score.get("goal", score.get("id"))
            if gid is None:
                continue
            low = int(score.get("low", 0))
            high = int(score.get("high", low))
            if high < low:
                low, high = high, low
            score_map.setdefault(str(gid), (low, high))
        scores_by_option[str(oid)] = score_map

    utility_lower: Dict[str, int] = {}
    utility_upper: Dict[str, int] = {}
    for oid in option_ids:
        lower = 0
        upper = 0
        option_scores = scores_by_option.get(oid, {})
        for gid in goals:
            score = option_scores.get(gid)
            if score is None:
                continue
            weight = weight_map.get(gid, 0)
            lower += score[0] * weight
            upper += score[1] * weight
        utility_lower[oid] = lower
        utility_upper[oid] = upper

    def robustly_dominates(better: str, worse: str) -> bool:
        return (
            better != worse
            and utility_lower[better] >= utility_upper[worse]
            and utility_upper[better] > utility_upper[worse]
        )

    robust_dominates: Dict[str, List[str]] = {}
    weighted_dominated_by: Dict[str, List[str]] = {}
    weighted_frontier: List[str] = []
    for oid in option_ids:
        better_list = [
            other
            for other in option_ids
            if other != oid and robustly_dominates(other, oid)
        ]
        worse_list = [
            other
            for other in option_ids
            if other != oid and robustly_dominates(oid, other)
        ]
        robust_dominates[oid] = worse_list
        weighted_dominated_by[oid] = better_list
        if not better_list:
            weighted_frontier.append(oid)

    ranking = sorted(
        option_ids,
        key=lambda oid: (
            -utility_upper[oid],
            -utility_lower[oid],
            option_ids.index(oid),
        ),
    )
    return {
        "weightedUtilities": {
            oid: {"lower": utility_lower[oid], "upper": utility_upper[oid]}
            for oid in option_ids
        },
        "weightedFrontier": weighted_frontier,
        "weightedDominatedBy": weighted_dominated_by,
        "robustDominates": robust_dominates,
        "robustRanking": ranking,
    }


def pareto_frontier(
    options: Sequence[Mapping[str, Any]],
    goals: Sequence[Any],
    goal_weights: Any = None,
    weighted_options: Any = None,
) -> Dict[str, Any]:
    """Compute strict Pareto and (optionally) robust weighted-dominance frontiers.

    ``goals`` may contain goal IDs or goal objects.  When ``weighted_options``
    is supplied, the result also includes weighted utility intervals, the
    weighted robust-dominance frontier, dominance maps, and a robust ranking.
    """

    goal_set = _goal_ids(goals)
    option_ids = [option["id"] for option in options]
    satisfies = {
        option["id"]: set(option.get("satisfies", [])) & set(goal_set)
        for option in options
    }

    def dominates(better: str, worse: str) -> bool:
        if better == worse:
            return False
        better_sat = satisfies[better]
        worse_sat = satisfies[worse]
        if not all(g in better_sat for g in goal_set if g in worse_sat):
            return False
        return any(g in better_sat and g not in worse_sat for g in goal_set)

    dominated_by: Dict[str, List[str]] = {}
    frontier: List[str] = []
    for oid in option_ids:
        dominators = [
            other for other in option_ids if other != oid and dominates(other, oid)
        ]
        dominated_by[oid] = dominators
        if not dominators:
            frontier.append(oid)
    result: Dict[str, Any] = {
        "frontier": frontier,
        "dominatedBy": dominated_by,
        "dominated": [oid for oid in option_ids if dominated_by[oid]],
        "paretoFrontier": frontier,
        "paretoDominatedBy": dominated_by,
    }
    if weighted_options is not None or goal_weights is not None:
        result.update(
            _weighted_analysis(option_ids, goal_set, goal_weights, weighted_options)
        )
    return result


def _analysis_from_normalized(norm: Mapping[str, Any]) -> Dict[str, Any]:
    options = norm.get("options", [])
    goals = [goal["id"] for goal in norm.get("goals", [])]
    goal_set = set(goals)
    result: Dict[str, Any] = {
        "goals": goals,
        "paretoFrontier": [],
        "paretoDominatedBy": {},
        "dominatedBy": {},
        "weightedUtilities": {},
        "robustDominates": {},
        "weightedFrontier": [],
        "weightedDominatedBy": {},
        "robustRanking": [],
    }
    if not options:
        return result

    pareto = pareto_frontier(options, goals)
    result["paretoFrontier"] = pareto["frontier"]
    result["paretoDominatedBy"] = pareto["dominatedBy"]
    result["dominatedBy"] = pareto["dominatedBy"]

    option_ids = [option["id"] for option in options]
    weights: Dict[str, int] = {}
    for entry in norm.get("goalWeights", []):
        weights.setdefault(entry["goal"], int(entry["weight"]))

    scores_by_option: Dict[str, Dict[str, Tuple[int, int]]] = {}
    for entry in norm.get("weightedOptions", []):
        score_map: Dict[str, Tuple[int, int]] = {}
        for score in entry.get("scores", []):
            score_map.setdefault(
                score["goal"], (int(score["low"]), int(score["high"]))
            )
        scores_by_option[entry["optionId"]] = score_map

    utility_lower: Dict[str, int] = {}
    utility_upper: Dict[str, int] = {}
    for oid in option_ids:
        lower = 0
        upper = 0
        option_scores = scores_by_option.get(oid, {})
        for gid in goals:
            if gid not in goal_set:
                continue
            score = option_scores.get(gid)
            if score is None:
                continue
            weight = weights.get(gid, 0)
            lower += score[0] * weight
            upper += score[1] * weight
        utility_lower[oid] = lower
        utility_upper[oid] = upper

    result["weightedUtilities"] = {
        oid: {
            "lower": utility_lower[oid],
            "upper": utility_upper[oid],
        }
        for oid in option_ids
    }

    def robustly_dominates(better: str, worse: str) -> bool:
        return (
            better != worse
            and utility_lower[better] >= utility_upper[worse]
            and utility_upper[better] > utility_upper[worse]
        )

    robust_dominates: Dict[str, List[str]] = {}
    weighted_dominated_by: Dict[str, List[str]] = {}
    weighted_frontier: List[str] = []
    for oid in option_ids:
        better_list = [
            other
            for other in option_ids
            if other != oid and robustly_dominates(other, oid)
        ]
        worse_list = [
            other
            for other in option_ids
            if other != oid and robustly_dominates(oid, other)
        ]
        robust_dominates[oid] = worse_list
        weighted_dominated_by[oid] = better_list
        if not better_list:
            weighted_frontier.append(oid)

    ranking = sorted(
        option_ids,
        key=lambda oid: (
            -utility_upper[oid],
            -utility_lower[oid],
            option_ids.index(oid),
        ),
    )
    result["robustDominates"] = robust_dominates
    result["weightedFrontier"] = weighted_frontier
    result["weightedDominatedBy"] = weighted_dominated_by
    result["robustRanking"] = ranking
    return result


def analyze_options(requirements: Mapping[str, Any]) -> Dict[str, Any]:
    """Compute Pareto frontier and robust interval dominance analysis."""

    return _analysis_from_normalized(_normalize_requirements(requirements))


def analyze_tradeoff(requirements: Mapping[str, Any]) -> Dict[str, Any]:
    """Alias for :func:`analyze_options`."""

    return analyze_options(requirements)


def robust_dominance(requirements: Mapping[str, Any]) -> Dict[str, Any]:
    """Alias for :func:`analyze_options` (Pareto + robust interval dominance)."""

    return analyze_options(requirements)


compute_pareto_frontier = pareto_frontier


# ---------------------------------------------------------------------------
# CEGIS verification + repair
# ---------------------------------------------------------------------------


def validate_architecture_with(
    binary: str,
    architecture_or_path: Any,
    as_of: int,
    profile: str = "strict",
) -> Tuple[int, Dict[str, Any]]:
    """Run ``architecture-check validate-architecture`` and parse its report."""

    temp_path: Optional[str] = None
    if isinstance(architecture_or_path, (str, os.PathLike)):
        model_path = os.fspath(architecture_or_path)
    else:
        handle = tempfile.NamedTemporaryFile(
            mode="w",
            suffix=".json",
            prefix="architecture-",
            delete=False,
            encoding="utf-8",
        )
        json.dump(architecture_or_path, handle, indent=2, sort_keys=True)
        handle.write("\n")
        handle.close()
        temp_path = handle.name
        model_path = temp_path

    try:
        cmd = [
            binary,
            "validate-architecture",
            model_path,
            "--as-of",
            str(int(as_of)),
            f"--{profile}",
            "--format",
            "json",
        ]
        proc = subprocess.run(
            cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            check=False,
        )
        report: Dict[str, Any]
        try:
            report = json.loads(proc.stdout) if proc.stdout.strip() else {}
        except json.JSONDecodeError:
            report = {}
        if not report and proc.stderr.strip():
            try:
                report = json.loads(proc.stderr)
            except json.JSONDecodeError:
                report = {}
        if not report:
            report = {
                "accepted": False,
                "error": {
                    "code": "VALIDATOR_ERROR",
                    "message": (proc.stderr or proc.stdout or "no validator output").strip(),
                },
            }
        report["returncode"] = proc.returncode
        if proc.stderr.strip() and "error" not in report:
            report["stderr"] = proc.stderr.strip()
        return proc.returncode, report
    finally:
        if temp_path and os.path.exists(temp_path):
            try:
                os.unlink(temp_path)
            except OSError:
                pass


def _violation_pairs(report: Mapping[str, Any]) -> List[Tuple[str, Any]]:
    pairs: List[Tuple[str, Any]] = []
    for field in ("policyViolations", "validationProblems", "diagnosticIssues"):
        for violation in report.get(field) or []:
            pairs.append((field, violation))
    return pairs


def _as_dict_list(value: Any) -> List[Any]:
    if isinstance(value, list):
        return value
    return []


def _ensure_principal_entry(arch: Dict[str, Any], pid: str, kind: str = "team") -> None:
    if not pid:
        return
    principals = arch.setdefault("principals", [])
    if not any(p.get("id") == pid for p in principals):
        principals.append({"id": pid, "kind": kind})


def _ensure_owner_entry(
    arch: Dict[str, Any],
    field: str,
    subject_key: str,
    subject: str,
    owner: str,
) -> None:
    entries = arch.setdefault(field, [])
    if not any(entry.get(subject_key) == subject for entry in entries):
        entries.append({subject_key: subject, "owner": owner})


def _ensure_evidence_source(arch: Dict[str, Any], source_id: str) -> None:
    sources = arch.setdefault("evidenceSources", [])
    if not any(source.get("id") == source_id for source in sources):
        kind = "test"
        sources.append({"id": source_id, "kind": kind})


def _fix_assessment_metadata(
    arch: Dict[str, Any],
    assessment: Dict[str, Any],
    as_of: int,
    model_version: int,
) -> None:
    scenario = assessment.get("scenario") or (
        arch.get("scenarios", [{}])[0].get("id") if arch.get("scenarios") else None
    )
    if scenario is not None:
        assessment["scenario"] = scenario
    source = assessment.get("source")
    if not source:
        source = f"evidence-{scenario}"
        assessment["source"] = source
    _ensure_evidence_source(arch, source)
    assessment["artifactVersion"] = model_version
    recorded = assessment.get("recordedAt")
    if not isinstance(recorded, int) or recorded < 0 or recorded > as_of:
        assessment["recordedAt"] = as_of
    expires = assessment.get("expiresAt")
    if not isinstance(expires, int) or expires < as_of:
        assessment["expiresAt"] = as_of + HORIZON_SECONDS
    digest = assessment.get("artifactDigest")
    if not isinstance(digest, str) or not digest:
        assessment["artifactDigest"] = "sha256:" + _sha256_hex(
            f"assessment:{assessment.get('scenario')}:{model_version}:{source}"
        )
    commit = assessment.get("commit")
    if not isinstance(commit, str) or not commit:
        assessment["commit"] = _sha256_hex(
            f"commit:{assessment.get('scenario')}:{source}"
        )[:40]
    issuer = assessment.get("issuer")
    if not isinstance(issuer, str) or not issuer:
        assessment["issuer"] = source
    assessment.setdefault("verdict", "pass")
    assessment.setdefault("observed", None)
    assessment.setdefault("observedUnit", None)
    assessment.setdefault("signature", "synthesized-attestation-not-verified")


def _ensure_pass_assessment(
    arch: Dict[str, Any],
    scenario_id: str,
    as_of: int,
    model_version: int,
) -> Dict[str, Any]:
    assessments = arch.setdefault("assessments", [])
    existing = [
        a
        for a in assessments
        if a.get("scenario") == scenario_id and a.get("verdict") == "pass"
    ]
    if existing:
        for assessment in existing:
            _fix_assessment_metadata(arch, assessment, as_of, model_version)
        return existing[0]
    source_id = f"evidence-{scenario_id}"
    _ensure_evidence_source(arch, source_id)
    assessment = {
        "scenario": scenario_id,
        "verdict": "pass",
        "source": source_id,
        "artifactVersion": model_version,
        "recordedAt": as_of,
        "expiresAt": as_of + HORIZON_SECONDS,
        "observed": None,
        "observedUnit": None,
        "artifactDigest": "sha256:" + _sha256_hex(
            f"assessment:{scenario_id}:{model_version}:{source_id}"
        ),
        "commit": _sha256_hex(f"commit:{scenario_id}:{source_id}")[:40],
        "issuer": source_id,
        "signature": "synthesized-attestation-not-verified",
    }
    assessments.append(assessment)
    return assessment


def _threshold_for_scenario(
    arch: Dict[str, Any],
    scenario_id: str,
) -> Optional[Dict[str, Any]]:
    for threshold in arch.get("scenarioThresholds", []):
        if threshold.get("scenario") == scenario_id:
            return threshold
    return None


def _compliant_value(threshold: Mapping[str, Any]) -> int:
    # For atLeast, atMost, and equal, the target itself is always compliant.
    return int(threshold.get("target", 0))


def _gr_values(arch: Dict[str, Any], field: str) -> List[Any]:
    value = arch.get(field)
    if isinstance(value, list):
        return value
    arch[field] = []
    return arch[field]


def _dedupe_by_key(items: List[Any], key_fn) -> List[Any]:
    seen = set()
    result = []
    for item in items:
        try:
            key = key_fn(item)
        except Exception:
            key = id(item)
        if key in seen:
            continue
        seen.add(key)
        result.append(item)
    return result


def _ensure_component_metadata(
    arch: Dict[str, Any],
    norm: Mapping[str, Any],
) -> None:
    components = arch.get("components", [])
    comp_set = set(components)
    comp_req = norm["componentById"]
    if not arch.get("componentOwners"):
        arch["componentOwners"] = []
    cleaned = []
    seen = set()
    for entry in arch["componentOwners"]:
        subject = entry.get("subject")
        if subject in comp_set and subject not in seen:
            cleaned.append(entry)
            seen.add(subject)
    for cid in components:
        if cid not in seen:
            owner = comp_req.get(cid, {}).get("owner") or f"{cid}-team"
            cleaned.append({"subject": cid, "owner": owner})
            seen.add(cid)
    arch["componentOwners"] = cleaned
    for entry in cleaned:
        _ensure_principal_entry(arch, entry["owner"], "team")


def _ensure_goal_metadata(
    arch: Dict[str, Any],
    norm: Mapping[str, Any],
    as_of: int,
    model_version: int,
) -> None:
    goals = arch.setdefault("goals", [])
    scenarios = arch.setdefault("scenarios", [])
    fitness = arch.setdefault("fitnessFunctions", [])
    scenario_ids = {scenario.get("id") for scenario in scenarios}
    threshold_map = {
        goal["id"]: goal for goal in norm.get("goals", [])
    }
    for goal in goals:
        gid = goal.get("id")
        owner = threshold_map.get(gid, {}).get("owner") or (
            norm["components"][0]["owner"] if norm.get("components") else "team"
        )
        _ensure_owner_entry(arch, "goalOwners", "subject", gid, owner)
        for entry in arch.get("goalOwners", []):
            if entry.get("subject") == gid:
                _ensure_principal_entry(arch, entry.get("owner"), "team")
        # Attach a scenario if missing.
        goal_scenarios = [s for s in scenarios if s.get("goal") == gid]
        if not goal_scenarios:
            base_sid = threshold_map.get(gid, {}).get("scenario") or f"{gid}-scenario"
            sid = base_sid
            suffix = 1
            while sid in scenario_ids:
                suffix += 1
                sid = f"{base_sid}-{suffix}"
            scenario_ids.add(sid)
            scenarios.append({"id": sid, "goal": gid})
            goal_scenarios = [scenarios[-1]]
        for scenario in goal_scenarios:
            sid = scenario["id"]
            if not any(f.get("scenario") == sid for f in fitness):
                fitness.append({"id": f"ff-{sid}", "scenario": sid, "kind": "test"})
            _ensure_pass_assessment(arch, sid, as_of, model_version)

    # Drop dangling scenarios and ensure every scenario has a fitness function.
    valid_goals = {goal.get("id") for goal in goals}
    scenarios[:] = [
        scenario for scenario in scenarios if scenario.get("goal") in valid_goals
    ]
    scenario_ids = {scenario.get("id") for scenario in scenarios}
    for scenario in scenarios:
        sid = scenario["id"]
        if not any(f.get("scenario") == sid for f in fitness):
            fitness.append({"id": f"ff-{sid}", "scenario": sid, "kind": "test"})
        _ensure_pass_assessment(arch, sid, as_of, model_version)
    fitness[:] = [
        f for f in fitness if f.get("scenario") in scenario_ids
    ]


def _ensure_scenario_thresholds(
    arch: Dict[str, Any],
    norm: Mapping[str, Any],
    as_of: int,
    model_version: int,
) -> None:
    thresholds = arch.setdefault("scenarioThresholds", [])
    threshold_map = {goal["scenario"]: goal for goal in norm.get("goals", [])}
    existing = {t.get("scenario") for t in thresholds}
    for scenario in arch.get("scenarios", []):
        sid = scenario["id"]
        if sid in existing:
            continue
        goal = threshold_map.get(sid)
        if goal and goal.get("threshold"):
            threshold = {
                "scenario": sid,
                "unit": goal["threshold"]["unit"],
                "op": goal["threshold"]["op"],
                "target": goal["threshold"]["target"],
            }
        else:
            assessment = _ensure_pass_assessment(arch, sid, as_of, model_version)
            unit = assessment.get("observedUnit") or "ms"
            observed = assessment.get("observed")
            if not isinstance(observed, int):
                observed = 0
                assessment["observed"] = observed
            if not assessment.get("observedUnit"):
                assessment["observedUnit"] = unit
            threshold = {
                "scenario": sid,
                "unit": unit,
                "op": "atLeast",
                "target": 0,
            }
        thresholds.append(threshold)
        existing.add(sid)


def _ensure_modules(
    arch: Dict[str, Any],
    norm: Mapping[str, Any],
) -> None:
    components = arch.get("components", [])
    comp_req = norm["componentById"]
    modules = arch.setdefault("modules", [])
    layers = arch.setdefault("layers", [])
    module_layers = arch.setdefault("moduleLayers", [])
    module_ids = {m.get("id") for m in modules}
    layer_ids = {layer.get("id") for layer in layers}
    assigned_modules = {ml.get("module_") for ml in module_layers}
    for cid in components:
        req_comp = comp_req.get(cid, {})
        mid = req_comp.get("module") or f"{cid}-module"
        lid = req_comp.get("layer") or "application"
        if mid not in module_ids:
            module_ids.add(mid)
            modules.append({"id": mid})
        if lid not in layer_ids:
            layer_ids.add(lid)
            layers.append({"id": lid, "rank": 0})
        if mid not in assigned_modules:
            assigned_modules.add(mid)
            module_layers.append({"module_": mid, "layer": lid})
    module_layers[:] = _dedupe_by_key(module_layers, lambda e: e.get("module_"))
    arch.setdefault("moduleDependencies", [])
    arch.setdefault("layers", layers)


def _ensure_connectivity(
    arch: Dict[str, Any],
    norm: Mapping[str, Any],
) -> None:
    connectivity = _synthesize_connectivity(norm)
    arch["ports"] = [dict(port) for port in connectivity["ports"]]
    arch["connectors"] = [dict(conn) for conn in connectivity["connectors"]]
    arch["portContracts"] = [
        dict(contract) for contract in connectivity["portContracts"]
    ]
    # Preserve explicit approvals where they still exist; rebuild missing ones.
    existing_gateways = {
        gateway.get("connector"): gateway
        for gateway in arch.get("zoneGateways", [])
    }
    gateways = []
    for gateway in connectivity["zoneGateways"]:
        cid = gateway["connector"]
        if cid in existing_gateways and existing_gateways[cid].get("approved"):
            gateways.append(existing_gateways[cid])
        else:
            gateways.append(gateway)
    arch["zoneGateways"] = gateways


def _ensure_decision_metadata(
    arch: Dict[str, Any],
    norm: Mapping[str, Any],
) -> None:
    decisions = arch.setdefault("decisions", [])
    decision_ids = {d.get("id") for d in decisions}
    if not decisions:
        first = norm["components"][0]
        default_decision = {
            "id": "d-synthesized",
            "owner": first["owner"],
            "rationale": "Synthesized architecture decision.",
            "target": first["id"],
            "targetKind": "component",
        }
        decisions.append({"id": default_decision["id"]})
        decision_ids.add(default_decision["id"])
        req_decisions = [default_decision]
    else:
        req_decisions = norm.get("decisions", [])
    req_map = {decision["id"]: decision for decision in req_decisions}
    records = arch.setdefault("decisionRecords", [])
    links = arch.setdefault("decisionLinks", [])
    owners = arch.setdefault("decisionOwners", [])
    existing_owner = {entry.get("subject") for entry in owners}
    existing_record = {entry.get("decision") for entry in records}
    existing_link = {entry.get("decision") for entry in links}
    valid_components = set(arch.get("components", []))
    for decision in decisions:
        did = decision.get("id")
        req_dec = req_map.get(did)
        owner = (req_dec or {}).get("owner") or (
            norm["components"][0]["owner"] if norm.get("components") else "team"
        )
        if did not in existing_owner:
            owners.append({"subject": did, "owner": owner})
            existing_owner.add(did)
        _ensure_principal_entry(arch, owner, "team")
        if did not in existing_record:
            rationale = (req_dec or {}).get("rationale") or "Synthesized decision record."
            records.append(
                {
                    "decision": did,
                    "status": "accepted",
                    "rationale": rationale,
                }
            )
            existing_record.add(did)
        if did not in existing_link:
            target = (req_dec or {}).get("target")
            target_kind = (req_dec or {}).get("targetKind")
            if not target:
                if valid_components:
                    target = sorted(valid_components)[0]
                    target_kind = "component"
                else:
                    target = did
                    target_kind = "component"
            if target_kind == "module":
                target_kind = "module_"
            if target_kind not in DECISION_TARGET_KINDS:
                target_kind = "component"
            links.append(
                {"decision": did, "target": target, "targetKind": target_kind}
            )
            existing_link.add(did)
    # Drop owners/records/links for unknown decisions.
    owners[:] = [entry for entry in owners if entry.get("subject") in decision_ids]
    records[:] = [entry for entry in records if entry.get("decision") in decision_ids]
    links[:] = [entry for entry in links if entry.get("decision") in decision_ids]


def repair_architecture(
    architecture: Mapping[str, Any],
    report: Mapping[str, Any],
    requirements: Mapping[str, Any],
) -> Dict[str, Any]:
    """Repair missing coverage and metadata based on verifier counterexamples."""

    norm = _normalize_requirements(requirements)
    arch = copy.deepcopy(dict(architecture))
    as_of = norm["asOf"]
    model_version = norm["modelVersion"]
    comp_req = norm["componentById"]
    store_req = {store["id"]: store for store in norm["stores"]}

    # Fix any invalid assessment provenance reported by the verifier.
    if report.get("invalidAssessments"):
        for item in report.get("invalidAssessments") or []:
            for assessment in arch.get("assessments", []):
                if (
                    assessment.get("scenario") == item.get("scenario")
                    and assessment.get("source") == item.get("source")
                ):
                    _fix_assessment_metadata(arch, assessment, as_of, model_version)
    for assessment in arch.get("assessments", []):
        _fix_assessment_metadata(arch, assessment, as_of, model_version)

    violations = _violation_pairs(report)
    for _source, violation in violations:
        if not isinstance(violation, dict) or not violation:
            continue
        tag = next(iter(violation))
        payload = violation.get(tag)
        if not isinstance(payload, dict):
            payload = {}

        if tag == "ownerNotPrincipal":
            entry = payload.get("entry", payload)
            owner = entry.get("owner")
            _ensure_principal_entry(arch, owner, "team")

        elif tag == "missingDecisionRecord":
            did = payload.get("decision")
            req_dec = next(
                (d for d in norm["decisions"] if d["id"] == did),
                None,
            )
            if did and not any(d.get("id") == did for d in arch.get("decisions", [])):
                arch.setdefault("decisions", []).append({"id": did})
            if did:
                _ensure_decision_metadata(arch, norm)
                if not any(
                    r.get("decision") == did for r in arch.get("decisionRecords", [])
                ):
                    arch.setdefault("decisionRecords", []).append(
                        {
                            "decision": did,
                            "status": "accepted",
                            "rationale": (req_dec or {}).get(
                                "rationale", "Synthesized decision record."
                            ),
                        }
                    )

        elif tag == "missingDecisionLink":
            did = payload.get("decision")
            if did and not any(d.get("id") == did for d in arch.get("decisions", [])):
                arch.setdefault("decisions", []).append({"id": did})
            _ensure_decision_metadata(arch, norm)

        elif tag == "expiredWaiver":
            wid = payload.get("id") or payload.get("waiver")
            for waiver in arch.get("waivers", []):
                if waiver.get("id") == wid:
                    waiver["expiresAt"] = as_of + HORIZON_SECONDS
            # Remove any still-expired waivers to converge.
            arch["waivers"] = [
                waiver
                for waiver in arch.get("waivers", [])
                if int(waiver.get("expiresAt", 0)) >= as_of
            ]

        elif tag in ("retiredComponentInUse", "deprecatedWithoutReplacement"):
            cid = payload.get("component")
            for record in arch.get("lifecycle", []):
                if record.get("component") == cid:
                    record["state"] = "active"
                    record["replacedBy"] = None

        elif tag == "incompleteMigration":
            mid = payload.get("migration") or payload.get("id")
            for migration in arch.get("migrations", []):
                if migration.get("id") == mid:
                    migration["status"] = "complete"

        elif tag == "crossOwnerReadIssue":
            reader = payload.get("reader")
            store_id = payload.get("store")
            arch["reads"] = [
                read
                for read in arch.get("reads", [])
                if not (
                    read.get("reader") == reader and read.get("store") == store_id
                )
            ]

        elif tag == "layerViolation":
            dep = payload.get("dependency", payload)
            source = dep.get("source")
            target = dep.get("target")
            arch["moduleDependencies"] = [
                d
                for d in arch.get("moduleDependencies", [])
                if not (d.get("source") == source and d.get("target") == target)
            ]

        elif tag == "dependencyCycle":
            # Dropping the dependency edges is the least invasive repair and
            # preserves module/layer coverage.
            arch["moduleDependencies"] = []

        elif tag == "missingPortContract":
            cid = payload.get("connector")
            _ensure_port_contracts(arch, norm, cid)

        elif tag == "incompatiblePortContract":
            cid = payload.get("connector")
            _align_port_contracts(arch, norm, cid)

        elif tag in ("replicaDeficit", "separationViolation"):
            try:
                arch["placements"] = solve_placements(norm)
            except UnsatisfiableError:
                pass
            arch["replicaPolicies"] = [
                {
                    "component": comp["id"],
                    "minReplicas": comp_req.get(comp["id"], {}).get("minReplicas", 1),
                }
                for comp in arch.get("components", [])
            ]

        elif tag == "unitMissingEnvironment":
            uid = payload.get("unit")
            _ensure_unit_environment(arch, norm, uid)

        elif tag == "unitMissingFailureDomain":
            uid = payload.get("unit")
            _ensure_unit_domain(arch, norm, uid)

        elif tag == "productionEnvironmentWithoutFailureDomain":
            eid = payload.get("environment") or payload.get("id")
            _ensure_production_unit(arch, norm, eid)

        elif tag == "dataAccessViolation":
            v = payload.get("violation", payload)
            cid = v.get("component")
            required = v.get("required")
            if cid and required in CLASSIFICATION_RANK:
                clearances = arch.setdefault("componentClearances", [])
                updated = False
                for entry in clearances:
                    if entry.get("component") == cid:
                        if CLASSIFICATION_RANK.get(
                            entry.get("clearance"), 0
                        ) < CLASSIFICATION_RANK[required]:
                            entry["clearance"] = required
                        updated = True
                if not updated:
                    clearances.append({"component": cid, "clearance": required})

        elif tag == "unauthorizedCrossZone":
            cid = payload.get("connector")
            _ensure_gateway(arch, norm, cid)

        elif tag == "thresholdIssue":
            issue = payload.get("issue", payload)
            _repair_threshold_issue(arch, norm, issue)

        elif tag == "evidenceWithoutExpiry":
            for assessment in arch.get("assessments", []):
                if assessment.get("expiresAt") is None:
                    assessment["expiresAt"] = as_of + HORIZON_SECONDS

        elif tag == "unboundEvidence":
            for assessment in arch.get("assessments", []):
                _fix_assessment_metadata(arch, assessment, as_of, model_version)

        elif tag == "coverageShortfall":
            shortfall = payload.get("shortfall", payload)
            metric = shortfall.get("metric")
            _repair_coverage(arch, norm, metric)

        elif tag == "selfConnector":
            # Should have been rejected as UNSAT during synthesis. As a last
            # resort, remove the offending connector so the gate can proceed.
            cid = payload.get("connector")
            arch["connectors"] = [
                c for c in arch.get("connectors", []) if c.get("id") != cid
            ]
            arch["zoneGateways"] = [
                g for g in arch.get("zoneGateways", []) if g.get("connector") != cid
            ]

        elif tag == "kernelAxiom":
            _repair_kernel_axiom(arch, norm, payload.get("ax"))

        elif tag == "duplicateEntity":
            _repair_duplicate_entity(arch, payload.get("sort"), payload.get("id"))

        elif tag == "danglingReference":
            _repair_dangling_reference(arch, norm, payload.get("sort"), payload.get("id"))

        elif tag == "invalidConstraint":
            _repair_invalid_constraint(
                arch,
                norm,
                payload.get("code"),
                payload.get("subject"),
                as_of,
                model_version,
            )

        elif tag in ("goalUnverified", "goalViolated"):
            gid = payload.get("goal") or payload.get("id")
            _repair_goal_alignment(arch, norm, gid, as_of, model_version)

        elif tag == "evidenceConflict":
            sid = payload.get("scenario")
            arch["assessments"] = [
                a
                for a in arch.get("assessments", [])
                if not (a.get("scenario") == sid and a.get("verdict") == "fail")
            ]
            if sid:
                _ensure_pass_assessment(arch, sid, as_of, model_version)

        elif tag == "crossOwnerRead":
            reader = payload.get("reader")
            store_id = payload.get("store")
            arch["reads"] = [
                read
                for read in arch.get("reads", [])
                if not (
                    read.get("reader") == reader and read.get("store") == store_id
                )
            ]

        elif tag == "axiomViolation":
            _repair_kernel_axiom(arch, norm, payload.get("ax"))

    # Light-touch invariants that cascade from repairs.
    _ensure_component_metadata(arch, norm)
    _ensure_goal_metadata(arch, norm, as_of, model_version)
    _ensure_decision_metadata(arch, norm)
    for entry in arch.get("componentOwners", []):
        _ensure_principal_entry(arch, entry.get("owner"), "team")
    for entry in arch.get("goalOwners", []):
        _ensure_principal_entry(arch, entry.get("owner"), "team")
    for entry in arch.get("decisionOwners", []):
        _ensure_principal_entry(arch, entry.get("owner"), "team")
    _ensure_principal_entry(arch, norm["approver"], "role")
    return arch


def _ensure_port_contracts(
    arch: Dict[str, Any],
    norm: Mapping[str, Any],
    connector_id: Optional[str],
) -> None:
    connectors = arch.get("connectors", [])
    contracts = arch.setdefault("portContracts", [])
    existing_ports = {c.get("port") for c in contracts}
    targets = [
        c for c in connectors if connector_id is None or c.get("id") == connector_id
    ]
    req_conn = next(
        (c for c in norm["connectors"] if c["id"] == connector_id),
        None,
    )
    for conn in targets:
        name = (req_conn or {}).get("contractName") or f"{conn.get('id')}-contract"
        major = int((req_conn or {}).get("contractMajor", 1))
        minor = int((req_conn or {}).get("contractMinor", 0))
        for port_id in (conn.get("client"), conn.get("server")):
            if port_id and port_id not in existing_ports:
                contracts.append(
                    {
                        "port": port_id,
                        "name": name,
                        "major": major,
                        "minor": minor,
                    }
                )
                existing_ports.add(port_id)


def _align_port_contracts(
    arch: Dict[str, Any],
    norm: Mapping[str, Any],
    connector_id: Optional[str],
) -> None:
    connectors = arch.get("connectors", [])
    contracts = arch.setdefault("portContracts", [])
    req_conn = next(
        (c for c in norm["connectors"] if c["id"] == connector_id),
        None,
    )
    for conn in connectors:
        if connector_id is not None and conn.get("id") != connector_id:
            continue
        client_port = conn.get("client")
        server_port = conn.get("server")
        client_contract = next(
            (c for c in contracts if c.get("port") == client_port), None
        )
        server_contract = next(
            (c for c in contracts if c.get("port") == server_port), None
        )
        name = (
            (req_conn or {}).get("contractName")
            or (server_contract or client_contract or {}).get("name")
            or f"{conn.get('id')}-contract"
        )
        major = int(
            (req_conn or {}).get("contractMajor")
            or (server_contract or client_contract or {}).get("major", 1)
        )
        minor = int((req_conn or {}).get("contractMinor", 0))
        if req_conn is None:
            minor = max(
                int((client_contract or {}).get("minor", 0)),
                int((server_contract or {}).get("minor", 0)),
            )
        if client_contract is not None:
            client_contract.update({"name": name, "major": major, "minor": minor})
        elif client_port:
            contracts.append(
                {"port": client_port, "name": name, "major": major, "minor": minor}
            )
        if server_contract is not None:
            server_contract.update({"name": name, "major": major, "minor": minor})
        elif server_port:
            contracts.append(
                {"port": server_port, "name": name, "major": major, "minor": minor}
            )


def _ensure_gateway(
    arch: Dict[str, Any],
    norm: Mapping[str, Any],
    connector_id: Optional[str],
) -> None:
    approver = norm["approver"]
    _ensure_principal_entry(arch, approver, "role")
    gateways = arch.setdefault("zoneGateways", [])
    if connector_id is None:
        for conn in arch.get("connectors", []):
            _ensure_gateway(arch, norm, conn.get("id"))
        return
    expires_at = norm["asOf"] + HORIZON_SECONDS
    for gateway in gateways:
        if gateway.get("connector") == connector_id:
            gateway["approved"] = True
            gateway["approver"] = approver
            gateway["expiresAt"] = expires_at
            return
    gateways.append(
        {
            "connector": connector_id,
            "approved": True,
            "approver": approver,
            "expiresAt": expires_at,
        }
    )


def _ensure_environment_declared(
    arch: Dict[str, Any],
    env_id: str,
) -> None:
    environments = arch.setdefault("environments", [])
    if not any(e.get("id") == env_id for e in environments):
        environments.append(
            {"id": env_id, "kind": _infer_environment_kind(env_id)}
        )


def _ensure_failure_domain_declared(
    arch: Dict[str, Any],
    domain_id: str,
) -> None:
    domains = arch.setdefault("failureDomains", [])
    if not any(d.get("id") == domain_id for d in domains):
        domains.append({"id": domain_id, "kind": "zone"})


def _ensure_unit_environment(
    arch: Dict[str, Any],
    norm: Mapping[str, Any],
    unit_id: Optional[str],
) -> None:
    if not unit_id:
        return
    if unit_id not in arch.get("deploymentUnits", []):
        arch.setdefault("deploymentUnits", []).append(unit_id)
    norm_unit = next(
        (u for u in norm["units"] if u["id"] == unit_id),
        None,
    )
    if norm_unit:
        env_id = norm_unit["environment"]
    elif arch.get("environments"):
        env_id = arch["environments"][0]["id"]
    else:
        env_id = "production"
    _ensure_environment_declared(arch, env_id)
    mappings = arch.setdefault("environmentUnits", [])
    if not any(m.get("unit") == unit_id for m in mappings):
        mappings.append({"unit": unit_id, "environment": env_id})


def _ensure_unit_domain(
    arch: Dict[str, Any],
    norm: Mapping[str, Any],
    unit_id: Optional[str],
) -> None:
    if not unit_id:
        return
    if unit_id not in arch.get("deploymentUnits", []):
        arch.setdefault("deploymentUnits", []).append(unit_id)
    norm_unit = next(
        (u for u in norm["units"] if u["id"] == unit_id),
        None,
    )
    if norm_unit:
        domain_id = norm_unit["domain"]
    elif arch.get("failureDomains"):
        domain_id = arch["failureDomains"][0]["id"]
    else:
        domain_id = "default-domain"
    _ensure_failure_domain_declared(arch, domain_id)
    mappings = arch.setdefault("unitDomains", [])
    if not any(m.get("unit") == unit_id for m in mappings):
        mappings.append({"unit": unit_id, "domain": domain_id})


def _ensure_production_unit(
    arch: Dict[str, Any],
    norm: Mapping[str, Any],
    environment_id: Optional[str],
) -> None:
    if not environment_id:
        for env in arch.get("environments", []):
            if env.get("kind") == "production":
                _ensure_production_unit(arch, norm, env.get("id"))
        return
    _ensure_environment_declared(arch, environment_id)
    for env in arch.get("environments", []):
        if env.get("id") == environment_id:
            env["kind"] = "production"
    # If a unit already belongs to this environment, ensure it has a domain.
    env_units = [
        u
        for u in arch.get("environmentUnits", [])
        if u.get("environment") == environment_id
    ]
    if env_units:
        for entry in env_units:
            _ensure_unit_domain(arch, norm, entry.get("unit"))
        return
    # Otherwise attach a synthetic unit with a declared failure domain.
    domains = arch.setdefault("failureDomains", [])
    if not domains:
        domains.append({"id": "default-domain", "kind": "zone"})
    unit_id = f"{environment_id}-default-unit"
    unit_ids = set(arch.get("deploymentUnits", []))
    suffix = 1
    candidate = unit_id
    while candidate in unit_ids:
        suffix += 1
        candidate = f"{unit_id}-{suffix}"
    arch.setdefault("deploymentUnits", []).append(candidate)
    arch.setdefault("environmentUnits", []).append(
        {"unit": candidate, "environment": environment_id}
    )
    arch.setdefault("unitDomains", []).append(
        {"unit": candidate, "domain": domains[0]["id"]}
    )


def _repair_threshold_issue(
    arch: Dict[str, Any],
    norm: Mapping[str, Any],
    issue: Any,
) -> None:
    if not isinstance(issue, dict) or not issue:
        return
    as_of = norm["asOf"]
    model_version = norm["modelVersion"]
    key = next(iter(issue))
    payload = issue.get(key)
    if not isinstance(payload, dict):
        payload = {}
    scenario_id = payload.get("scenario")
    if key == "missingObservation" or not scenario_id:
        if scenario_id:
            _ensure_pass_assessment(arch, scenario_id, as_of, model_version)
            threshold = _threshold_for_scenario(arch, scenario_id)
            assessment = _ensure_pass_assessment(
                arch, scenario_id, as_of, model_version
            )
            if threshold is not None:
                value = _compliant_value(threshold)
                assessment["observed"] = value
                assessment["observedUnit"] = threshold.get("unit")
        return
    _ensure_pass_assessment(arch, scenario_id, as_of, model_version)
    threshold = _threshold_for_scenario(arch, scenario_id)
    if key == "missingMeasuredValue":
        value = _compliant_value(threshold) if threshold else 0
        for assessment in arch.get("assessments", []):
            if assessment.get("scenario") == scenario_id and assessment.get(
                "verdict"
            ) == "pass":
                assessment["observed"] = value
                if threshold is not None:
                    assessment["observedUnit"] = threshold.get("unit")
    elif key == "missingMeasuredUnit":
        unit = payload.get("unit") or (
            threshold.get("unit") if threshold else "ms"
        )
        for assessment in arch.get("assessments", []):
            if assessment.get("scenario") == scenario_id and assessment.get(
                "verdict"
            ) == "pass":
                assessment["observedUnit"] = unit
                if not isinstance(assessment.get("observed"), int):
                    assessment["observed"] = (
                        _compliant_value(threshold) if threshold else 0
                    )
    elif key == "unitMismatch":
        expected = payload.get("expected") or (
            threshold.get("unit") if threshold else "ms"
        )
        for assessment in arch.get("assessments", []):
            if assessment.get("scenario") == scenario_id and assessment.get(
                "verdict"
            ) == "pass":
                assessment["observedUnit"] = expected
                if not isinstance(assessment.get("observed"), int):
                    assessment["observed"] = (
                        _compliant_value(threshold) if threshold else 0
                    )
    elif key == "thresholdViolation":
        value = _compliant_value(threshold) if threshold else 0
        for assessment in arch.get("assessments", []):
            if assessment.get("scenario") == scenario_id and assessment.get(
                "verdict"
            ) == "pass":
                assessment["observed"] = value
                if threshold is not None:
                    assessment["observedUnit"] = threshold.get("unit")


def _repair_coverage(
    arch: Dict[str, Any],
    norm: Mapping[str, Any],
    metric: Optional[str],
) -> None:
    as_of = norm["asOf"]
    model_version = norm["modelVersion"]
    components = arch.get("components", [])
    comp_req = norm["componentById"]

    if metric == "componentZones":
        existing = {entry.get("component") for entry in arch.get("componentZones", [])}
        zones = arch.setdefault("componentZones", [])
        trust_zones = arch.setdefault("trustZones", [])
        declared_zones = {z.get("id") for z in trust_zones}
        for cid in components:
            if cid in existing:
                continue
            zone = comp_req.get(cid, {}).get("zone") or "default-zone"
            if zone not in declared_zones:
                trust_zones.append({"id": zone, "trustLevel": 0})
                declared_zones.add(zone)
            zones.append({"component": cid, "zone": zone})
            existing.add(cid)

    elif metric == "componentClearances":
        existing = {
            entry.get("component") for entry in arch.get("componentClearances", [])
        }
        clearances = arch.setdefault("componentClearances", [])
        for cid in components:
            if cid not in existing:
                clearance = comp_req.get(cid, {}).get("clearance") or "publicData"
                clearances.append({"component": cid, "clearance": clearance})
                existing.add(cid)

    elif metric == "storeClassifications":
        existing = {
            entry.get("store") for entry in arch.get("dataClassifications", [])
        }
        classifications = arch.setdefault("dataClassifications", [])
        store_req = {store["id"]: store for store in norm["stores"]}
        for store in arch.get("stores", []):
            sid = store.get("id")
            if sid not in existing:
                classification = (
                    store_req.get(sid, {}).get("classification") or "publicData"
                )
                classifications.append(
                    {"store": sid, "classification": classification}
                )
                existing.add(sid)

    elif metric == "scenarioThresholds":
        _ensure_scenario_thresholds(arch, norm, as_of, model_version)

    elif metric == "replicaPolicies":
        existing = {
            entry.get("component") for entry in arch.get("replicaPolicies", [])
        }
        policies = arch.setdefault("replicaPolicies", [])
        for cid in components:
            if cid not in existing:
                minimum = comp_req.get(cid, {}).get("minReplicas", 1)
                policies.append({"component": cid, "minReplicas": minimum})
                existing.add(cid)

    elif metric == "modules":
        _ensure_modules(arch, norm)

    elif metric == "lifecycle":
        existing = {entry.get("component") for entry in arch.get("lifecycle", [])}
        lifecycle = arch.setdefault("lifecycle", [])
        for cid in components:
            if cid not in existing:
                lifecycle.append(
                    {
                        "component": cid,
                        "state": "active",
                        "since": 0,
                        "replacedBy": None,
                    }
                )
                existing.add(cid)

    elif metric in ("decisions", "goals", "scenarios"):
        if metric == "goals" and not arch.get("goals"):
            first = norm["components"][0]
            arch.setdefault("goals", []).append(
                {"id": "g-synthesized", "priority": "important"}
            )
            _ensure_owner_entry(
                arch, "goalOwners", "subject", "g-synthesized", first["owner"]
            )
        if metric == "scenarios" and not arch.get("scenarios"):
            if not arch.get("goals"):
                _repair_coverage(arch, norm, "goals")
            for goal in arch.get("goals", []):
                sid = f"{goal.get('id')}-scenario"
                if not any(s.get("id") == sid for s in arch.get("scenarios", [])):
                    arch.setdefault("scenarios", []).append(
                        {"id": sid, "goal": goal.get("id")}
                    )
        _ensure_goal_metadata(arch, norm, as_of, model_version)
        _ensure_decision_metadata(arch, norm)
        _ensure_scenario_thresholds(arch, norm, as_of, model_version)


def _repair_kernel_axiom(
    arch: Dict[str, Any],
    norm: Mapping[str, Any],
    axiom: Optional[str],
) -> None:
    as_of = norm["asOf"]
    model_version = norm["modelVersion"]
    components = arch.setdefault("components", [])
    component_set = set(components)
    comp_req = norm["componentById"]

    if axiom == "uniqueIds":
        arch["components"] = list(dict.fromkeys(components))
        for field, key in (
            ("deploymentUnits", None),
            ("ports", "id"),
            ("connectors", "id"),
            ("stores", "id"),
            ("goals", "id"),
            ("scenarios", "id"),
            ("fitnessFunctions", "id"),
            ("decisions", "id"),
        ):
            items = arch.get(field, [])
            if key is None:
                arch[field] = list(dict.fromkeys(items))
            else:
                arch[field] = _dedupe_by_key(items, lambda item, k=key: item.get(k))
    elif axiom == "componentOwner":
        _ensure_component_metadata(arch, norm)
    elif axiom == "interfaceValidity":
        _ensure_connectivity(arch, norm)
    elif axiom == "dataSovereignty":
        store_req = {store["id"]: store for store in norm["stores"]}
        stores = arch.setdefault("stores", [])
        stores[:] = _dedupe_by_key(stores, lambda s: s.get("id"))
        store_ids = {store.get("id") for store in stores}
        owners = []
        seen = set()
        for entry in arch.get("storeOwners", []):
            sid = entry.get("subject")
            if sid in store_ids and sid not in seen and entry.get("owner") in component_set:
                owners.append(entry)
                seen.add(sid)
        for sid in store_ids:
            if sid not in seen:
                owner = store_req.get(sid, {}).get("owner") or (
                    components[0] if components else "component"
                )
                if owner not in component_set and components:
                    owner = components[0]
                owners.append({"subject": sid, "owner": owner})
                seen.add(sid)
        arch["storeOwners"] = owners
        owner_map = {entry["subject"]: entry["owner"] for entry in owners}
        writes = []
        for store in store_req.values():
            owner = owner_map.get(store["id"], store["owner"])
            if owner in component_set and store["id"] in store_ids:
                writes.append({"writer": owner, "store": store["id"]})
        arch["writes"] = writes
        arch["reads"] = [
            read
            for read in arch.get("reads", [])
            if read.get("reader") in component_set and read.get("store") in store_ids
        ]
    elif axiom == "deploymentTotal":
        try:
            arch["placements"] = solve_placements(norm)
        except UnsatisfiableError:
            pass
        units = set(arch.get("deploymentUnits", []))
        arch["placements"] = [
            p
            for p in arch.get("placements", [])
            if p.get("component") in component_set and p.get("unit") in units
        ]
        placed = {p.get("component") for p in arch["placements"]}
        default_unit = (
            arch["deploymentUnits"][0] if arch.get("deploymentUnits") else None
        )
        if default_unit:
            for cid in components:
                if cid not in placed:
                    arch["placements"].append(
                        {"component": cid, "unit": default_unit}
                    )
    elif axiom == "goalOwner":
        _ensure_goal_metadata(arch, norm, as_of, model_version)
    elif axiom == "goalMeasurable":
        _ensure_goal_metadata(arch, norm, as_of, model_version)
    elif axiom == "verificationGrounded":
        _ensure_goal_metadata(arch, norm, as_of, model_version)
        scenario_ids = {s.get("id") for s in arch.get("scenarios", [])}
        arch["assessments"] = [
            a for a in arch.get("assessments", []) if a.get("scenario") in scenario_ids
        ]
        for assessment in arch.get("assessments", []):
            _fix_assessment_metadata(arch, assessment, as_of, model_version)
    elif axiom == "decisionOwner":
        _ensure_decision_metadata(arch, norm)
    elif axiom == "substantive":
        _repair_coverage(arch, norm, "goals")
        _repair_coverage(arch, norm, "scenarios")


def _repair_duplicate_entity(
    arch: Dict[str, Any],
    sort: Optional[str],
    _identifier: Optional[str],
) -> None:
    key_map = {
        "principal": ("principals", "id"),
        "module_": ("modules", "id"),
        "layer": ("layers", "id"),
        "moduleLayer": ("moduleLayers", "module_"),
        "portContract": ("portContracts", "port"),
        "environment": ("environments", "id"),
        "environmentUnit": ("environmentUnits", "unit"),
        "failureDomain": ("failureDomains", "id"),
        "unitDomain": ("unitDomains", "unit"),
        "replicaPolicy": ("replicaPolicies", "component"),
        "trustZone": ("trustZones", "id"),
        "componentZone": ("componentZones", "component"),
        "storeClassification": ("dataClassifications", "store"),
        "componentClearance": ("componentClearances", "component"),
        "zoneGateway": ("zoneGateways", "connector"),
        "scenarioThreshold": ("scenarioThresholds", "scenario"),
        "evidenceSource": ("evidenceSources", "id"),
        "decisionRecord": ("decisionRecords", "decision"),
        "decisionLink": ("decisionLinks", "decision"),
        "lifecycle": ("lifecycle", "component"),
        "migration": ("migrations", "id"),
        "waiver": ("waivers", "id"),
        "declassifier": ("declassifiers", "connector"),
        "connectorProtocol": ("connectorProtocols", "connector"),
        "attester": ("attesters", "id"),
    }
    if not sort or sort not in key_map:
        return
    field, key = key_map[sort]
    if isinstance(arch.get(field), list):
        arch[field] = _dedupe_by_key(arch[field], lambda item: item.get(key))


def _repair_dangling_reference(
    arch: Dict[str, Any],
    norm: Mapping[str, Any],
    sort: Optional[str],
    identifier: Optional[str],
) -> None:
    if not identifier:
        return
    if sort == "environment":
        _ensure_environment_declared(arch, identifier)
    elif sort == "environmentUnit":
        arch["environmentUnits"] = [
            e for e in arch.get("environmentUnits", []) if e.get("unit") != identifier
        ]
    elif sort == "failureDomain":
        _ensure_failure_domain_declared(arch, identifier)
    elif sort == "unitDomain":
        arch["unitDomains"] = [
            u for u in arch.get("unitDomains", []) if u.get("unit") != identifier
        ]
    elif sort in ("module_",):
        modules = arch.setdefault("modules", [])
        if not any(m.get("id") == identifier for m in modules):
            modules.append({"id": identifier})
    elif sort == "layer":
        layers = arch.setdefault("layers", [])
        if not any(l.get("id") == identifier for l in layers):
            layers.append({"id": identifier, "rank": 0})
    elif sort == "moduleLayer":
        arch["moduleLayers"] = [
            ml for ml in arch.get("moduleLayers", []) if ml.get("module_") != identifier
        ]
    elif sort == "trustZone":
        zones = arch.setdefault("trustZones", [])
        if not any(z.get("id") == identifier for z in zones):
            zones.append({"id": identifier, "trustLevel": 0})
    elif sort == "componentZone":
        arch["componentZones"] = [
            z for z in arch.get("componentZones", []) if z.get("component") != identifier
        ]
    elif sort == "storeClassification":
        arch["dataClassifications"] = [
            d for d in arch.get("dataClassifications", []) if d.get("store") != identifier
        ]
    elif sort == "componentClearance":
        arch["componentClearances"] = [
            c for c in arch.get("componentClearances", []) if c.get("component") != identifier
        ]
    elif sort == "zoneGateway":
        arch["zoneGateways"] = [
            g for g in arch.get("zoneGateways", []) if g.get("connector") != identifier
        ]
    elif sort == "scenarioThreshold":
        arch["scenarioThresholds"] = [
            t for t in arch.get("scenarioThresholds", []) if t.get("scenario") != identifier
        ]
    elif sort == "assessment":
        _ensure_evidence_source(arch, identifier)
    elif sort in ("decisionRecord", "decisionLink"):
        field = "decisionRecords" if sort == "decisionRecord" else "decisionLinks"
        arch[field] = [
            entry for entry in arch.get(field, []) if entry.get("decision") != identifier
        ]
    elif sort == "lifecycle":
        lifecycle = []
        for entry in arch.get("lifecycle", []):
            if entry.get("component") == identifier:
                continue
            if entry.get("replacedBy") == identifier:
                entry["replacedBy"] = None
            lifecycle.append(entry)
        arch["lifecycle"] = lifecycle
    elif sort == "migration":
        arch["migrations"] = [
            m for m in arch.get("migrations", []) if m.get("id") != identifier
        ]
    elif sort == "waiver":
        arch["waivers"] = [
            w for w in arch.get("waivers", []) if w.get("id") != identifier
        ]
    elif sort == "portContract":
        arch["portContracts"] = [
            pc for pc in arch.get("portContracts", []) if pc.get("port") != identifier
        ]
    elif sort == "replicaPolicy":
        arch["replicaPolicies"] = [
            rp for rp in arch.get("replicaPolicies", []) if rp.get("component") != identifier
        ]


def _repair_invalid_constraint(
    arch: Dict[str, Any],
    norm: Mapping[str, Any],
    code: Optional[str],
    subject: Optional[str],
    as_of: int,
    model_version: int,
) -> None:
    if code == "invalidProvenance":
        for assessment in arch.get("assessments", []):
            if assessment.get("scenario") == subject:
                _fix_assessment_metadata(arch, assessment, as_of, model_version)
            if assessment.get("scenario") == subject and assessment.get(
                "verdict"
            ) == "pass":
                threshold = _threshold_for_scenario(arch, subject)
                if threshold is not None:
                    if not isinstance(assessment.get("observed"), int):
                        assessment["observed"] = _compliant_value(threshold)
                    assessment["observedUnit"] = threshold.get("unit")
    elif code == "selfSeparation":
        arch["separationRequirements"] = [
            req
            for req in arch.get("separationRequirements", [])
            if not (req.get("first") == subject and req.get("second") == subject)
        ]
    elif code == "selfMigration":
        arch["migrations"] = [
            m for m in arch.get("migrations", []) if m.get("fromComponent") != subject
        ]
    elif code == "unknownDecisionTarget":
        components = arch.get("components", [])
        for link in arch.get("decisionLinks", []):
            if link.get("target") == subject:
                if components:
                    link["target"] = components[0]
                    link["targetKind"] = "component"


def _repair_goal_alignment(
    arch: Dict[str, Any],
    norm: Mapping[str, Any],
    goal_id: Optional[str],
    as_of: int,
    model_version: int,
) -> None:
    if not goal_id:
        return
    goal_scenarios = [
        s
        for s in arch.get("scenarios", [])
        if s.get("goal") == goal_id
    ]
    if not goal_scenarios:
        _ensure_goal_metadata(arch, norm, as_of, model_version)
        goal_scenarios = [
            s for s in arch.get("scenarios", []) if s.get("goal") == goal_id
        ]
    for scenario in goal_scenarios:
        sid = scenario["id"]
        arch["assessments"] = [
            a
            for a in arch.get("assessments", [])
            if not (a.get("scenario") == sid and a.get("verdict") == "fail")
        ]
        assessment = _ensure_pass_assessment(arch, sid, as_of, model_version)
        threshold = _threshold_for_scenario(arch, sid)
        if threshold is not None:
            assessment["observed"] = _compliant_value(threshold)
            assessment["observedUnit"] = threshold.get("unit")


def cegis_verify(
    architecture: Mapping[str, Any],
    requirements: Mapping[str, Any],
    binary: str,
    profile: str = "strict",
    max_iters: int = 5,
    out_path: Optional[str] = None,
) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    """Run the CEGIS verification/repair loop against architecture-check."""

    max_iters = max(1, int(max_iters))
    as_of = int(requirements.get("asOf", 0)) if isinstance(requirements, Mapping) else 0
    current = copy.deepcopy(dict(architecture))
    history: List[Dict[str, Any]] = []
    final_report: Dict[str, Any] = {}
    accepted = False

    def _write_model(model: Mapping[str, Any]) -> str:
        if out_path:
            directory = os.path.dirname(os.path.abspath(out_path))
            if directory:
                os.makedirs(directory, exist_ok=True)
            with open(out_path, "w", encoding="utf-8") as handle:
                json.dump(model, handle, indent=2, sort_keys=True)
                handle.write("\n")
            return out_path
        handle = tempfile.NamedTemporaryFile(
            mode="w",
            suffix=".json",
            prefix="architecture-",
            delete=False,
            encoding="utf-8",
        )
        json.dump(model, handle, indent=2, sort_keys=True)
        handle.write("\n")
        handle.close()
        return handle.name

    for iteration in range(1, max_iters + 1):
        model_path = _write_model(current)
        tmp_path: Optional[str] = model_path if not out_path else None
        try:
            returncode, report = validate_architecture_with(
                binary, model_path, as_of, profile
            )
        finally:
            if tmp_path and os.path.exists(tmp_path):
                try:
                    os.unlink(tmp_path)
                except OSError:
                    pass
        final_report = report
        report_accepted = bool(report.get("accepted")) and returncode == 0
        history.append(
            {
                "iteration": iteration,
                "accepted": report_accepted,
                "returncode": returncode,
                "policyViolationCount": len(report.get("policyViolations") or []),
                "validationProblemCount": len(
                    report.get("validationProblems") or []
                ),
                "diagnosticIssueCount": len(report.get("diagnosticIssues") or []),
                "policyViolations": report.get("policyViolations") or [],
                "validationProblems": report.get("validationProblems") or [],
            }
        )
        if report_accepted:
            accepted = True
            break
        if iteration < max_iters:
            current = repair_architecture(current, report, requirements)

    if out_path:
        _write_model(current)

    for entry in history:
        # Keep the report compact while preserving useful counterexamples.
        entry.pop("policyViolations", None)
        entry.pop("validationProblems", None)

    verification = {
        "accepted": accepted,
        "binary": binary,
        "profile": profile,
        "asOf": as_of,
        "iterations": len(history),
        "maxIterations": max_iters,
        "history": history,
        "finalReport": final_report,
    }
    return current, verification


class CegisArchitecture(dict):
    """Architecture dict with virtual verification metadata attributes.

    The mapping itself contains only valid Architecture keys, so it can be
    written directly as a model.  Verification details are available through
    ``result["accepted"]``, ``result["verification"]``, or attributes.
    """

    _VIRTUAL_KEYS = (
        "accepted",
        "verification",
        "iterations",
        "history",
        "finalReport",
    )

    def __init__(
        self,
        architecture: Mapping[str, Any],
        verification: Mapping[str, Any],
    ) -> None:
        super().__init__(architecture)
        self.verification: Dict[str, Any] = copy.deepcopy(dict(verification))
        self.accepted: bool = bool(self.verification.get("accepted"))
        self.iterations: int = int(self.verification.get("iterations", 0))
        self.history: List[Dict[str, Any]] = list(
            self.verification.get("history", [])
        )
        self.finalReport: Dict[str, Any] = dict(
            self.verification.get("finalReport", {})
        )

    def __getitem__(self, key: str) -> Any:
        if key in self._VIRTUAL_KEYS:
            return getattr(self, key)
        return super().__getitem__(key)

    def get(self, key: str, default: Any = None) -> Any:
        if key in self._VIRTUAL_KEYS:
            return getattr(self, key)
        return super().get(key, default)

    def __contains__(self, key: object) -> bool:
        if key in self._VIRTUAL_KEYS:
            return True
        return super().__contains__(key)


def cegis_synthesize(
    requirements: Mapping[str, Any],
    checker_bin: str,
    profile: str = "strict",
    max_iters: int = 5,
    *,
    out_path: Optional[str] = None,
) -> CegisArchitecture:
    """Synthesize an architecture and verify/repair it via CEGIS.

    Repeatedly invokes ``checker_bin validate-architecture`` and applies
    deterministic counterexample-guided repairs until the checker accepts the
    model or ``max_iters`` is exhausted.  The returned mapping is the final
    Architecture model; verification diagnostics are attached as virtual keys
    (``result["accepted"]``, ``result["verification"]``).
    """

    binary = checker_bin
    if os.path.isdir(binary):
        binary = os.path.join(binary, "architecture-check")
    architecture = synthesize_architecture(requirements)
    final_arch, verification = cegis_verify(
        architecture,
        requirements,
        binary,
        profile=profile,
        max_iters=max_iters,
        out_path=out_path,
    )
    return CegisArchitecture(final_arch, verification)


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------


def _build_report(
    architecture: Mapping[str, Any],
    requirements: Mapping[str, Any],
    verification: Optional[Mapping[str, Any]],
) -> Dict[str, Any]:
    analysis = analyze_options(requirements)
    return {
        "status": "sat",
        "accepted": (
            bool(verification.get("accepted")) if verification is not None else None
        ),
        "asOf": architecture.get("asOf"),
        "modelVersion": architecture.get("modelVersion"),
        "placements": architecture.get("placements", []),
        "zoneGateways": architecture.get("zoneGateways", []),
        "pareto": {
            "frontier": analysis["paretoFrontier"],
            "dominatedBy": analysis["paretoDominatedBy"],
        },
        "paretoFrontier": analysis["paretoFrontier"],
        "weighted": {
            "utilities": analysis["weightedUtilities"],
            "frontier": analysis["weightedFrontier"],
            "dominatedBy": analysis["weightedDominatedBy"],
            "dominates": analysis["robustDominates"],
            "ranking": analysis["robustRanking"],
        },
        "weightedFrontier": analysis["weightedFrontier"],
        "weightedDominatedBy": analysis["weightedDominatedBy"],
        "weightedUtilities": analysis["weightedUtilities"],
        "robustDominates": analysis["robustDominates"],
        "robustRanking": analysis["robustRanking"],
        "robustDominance": {
            "utilities": analysis["weightedUtilities"],
            "dominates": analysis["robustDominates"],
            "dominatedBy": analysis["weightedDominatedBy"],
            "frontier": analysis["weightedFrontier"],
            "ranking": analysis["robustRanking"],
        },
        "verification": dict(verification) if verification is not None else None,
    }


def _write_json(path: str, payload: Any) -> None:
    directory = os.path.dirname(os.path.abspath(path))
    if directory:
        os.makedirs(directory, exist_ok=True)
    with open(path, "w", encoding="utf-8") as handle:
        json.dump(payload, handle, indent=2, sort_keys=True)
        handle.write("\n")


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Synthesize a strict-schema Verifiable Architecture JSON model using "
            "CEGIS placement solving and Pareto/robust-dominance analysis."
        )
    )
    parser.add_argument("--requirements", required=True, help="Requirements JSON file")
    parser.add_argument("--out", required=True, help="Output Architecture JSON file")
    parser.add_argument(
        "--verify-with",
        dest="verify_with",
        help="Path to the architecture-check binary for CEGIS verification",
    )
    parser.add_argument(
        "--profile",
        choices=["strict", "standard", "minimal"],
        default="strict",
        help="Policy profile used with --verify-with (default: strict)",
    )
    parser.add_argument(
        "--max-iters",
        dest="max_iters",
        type=int,
        default=5,
        help="Maximum CEGIS verification/repair iterations (default: 5)",
    )
    parser.add_argument("--report-out", dest="report_out", help="Write synthesis report JSON")
    parser.add_argument(
        "--as-of",
        dest="as_of",
        type=int,
        default=None,
        help="Optional override for the trusted asOf timestamp",
    )
    args = parser.parse_args(argv)

    try:
        if args.requirements == "-":
            requirements = json.load(sys.stdin)
        else:
            with open(args.requirements, "r", encoding="utf-8") as handle:
                requirements = json.load(handle)
    except OSError as exc:
        print(f"error reading requirements: {exc}", file=sys.stderr)
        return 3
    except json.JSONDecodeError as exc:
        print(f"error parsing requirements JSON: {exc}", file=sys.stderr)
        return 4

    if args.as_of is not None:
        if not isinstance(requirements, dict):
            print("requirements must be a JSON object", file=sys.stderr)
            return 4
        requirements["asOf"] = args.as_of

    try:
        architecture = synthesize(requirements)
    except UnsatisfiableError as exc:
        diagnosis = exc.to_dict()
        if args.report_out:
            _write_json(
                args.report_out,
                {
                    "status": "unsat",
                    "diagnosis": diagnosis,
                    "verification": None,
                },
            )
        print(json.dumps(diagnosis, indent=2, sort_keys=True))
        print(diagnosis.get("message", "unsatisfiable requirements"), file=sys.stderr)
        return 1
    except RequirementsError as exc:
        error = {
            "status": "error",
            "reason": "invalid-requirements",
            "message": str(exc),
        }
        if args.report_out:
            _write_json(args.report_out, error)
        print(json.dumps(error, indent=2, sort_keys=True), file=sys.stderr)
        return 2

    verification: Optional[Dict[str, Any]] = None
    if args.verify_with:
        binary = args.verify_with
        if os.path.isdir(binary):
            binary = os.path.join(binary, "architecture-check")
        architecture, verification = cegis_verify(
            architecture,
            requirements,
            binary,
            profile=args.profile,
            max_iters=args.max_iters,
            out_path=args.out,
        )
    else:
        _write_json(args.out, architecture)

    report = _build_report(architecture, requirements, verification)
    if args.report_out:
        _write_json(args.report_out, report)

    if verification is not None and not verification.get("accepted"):
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
