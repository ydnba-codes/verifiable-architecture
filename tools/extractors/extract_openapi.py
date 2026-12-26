#!/usr/bin/env python3
"""Zero-dependency OpenAPI 3.x extractor for ports and port contracts."""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
import unicodedata
from typing import Any, Dict, List, Optional, Sequence, Tuple

_THIS_DIR = os.path.dirname(os.path.abspath(__file__))
if _THIS_DIR not in sys.path:
    sys.path.insert(0, _THIS_DIR)

from extract_k8s import parse_yaml_documents  # noqa: E402

IGNORED_DIRS = {".git", "node_modules", ".lake", "target", "dist", "__pycache__"}
SPEC_EXTENSIONS = (".json", ".yaml", ".yml")


def _slugify(value: str) -> str:
    normalized = unicodedata.normalize("NFKD", value)
    normalized = normalized.encode("ascii", "ignore").decode("ascii")
    slug = re.sub(r"[^a-z0-9]+", "-", normalized.lower()).strip("-")
    return slug or "api"


def _parse_semver(version: Any) -> Tuple[int, int]:
    text = str(version or "").strip()
    match = re.match(r"^v?(\d+)(?:\.(\d+))?(?:\.(\d+))?(?:[-+].*)?$", text)
    if match:
        return int(match.group(1)), int(match.group(2) or 0)
    fallback = re.search(r"(\d+)(?:\.(\d+))?", text)
    if fallback:
        return int(fallback.group(1)), int(fallback.group(2) or 0)
    return 0, 0


def _expand_spec_paths(paths: Sequence[str]) -> List[str]:
    files: List[str] = []
    for path in paths:
        if os.path.isdir(path):
            for root, dirs, names in os.walk(path):
                dirs[:] = sorted(d for d in dirs if d not in IGNORED_DIRS)
                for name in sorted(names):
                    if os.path.splitext(name)[1].lower() in SPEC_EXTENSIONS:
                        files.append(os.path.join(root, name))
        else:
            files.append(path)
    return sorted(dict.fromkeys(files))


def _load_spec(path: str) -> Optional[Dict[str, Any]]:
    with open(path, "r", encoding="utf-8", errors="replace") as handle:
        text = handle.read()
    extension = os.path.splitext(path)[1].lower()
    documents: List[Any]
    if extension == ".json":
        try:
            data = json.loads(text)
        except ValueError:
            return None
        documents = [data]
    else:
        try:
            documents = parse_yaml_documents(text)
        except Exception:
            return None
    if not documents:
        return None
    doc = documents[0]
    if not isinstance(doc, dict):
        return None
    return doc


def extract_openapi(spec_paths: Sequence[str]) -> dict:
    """Extract provided ports and port contracts from OpenAPI 3.x specs."""
    if isinstance(spec_paths, str):
        spec_paths = [spec_paths]
    ports_by_id: Dict[str, Dict[str, str]] = {}
    contracts_by_port: Dict[str, Dict[str, Any]] = {}

    for path in _expand_spec_paths(spec_paths):
        doc = _load_spec(path)
        if doc is None:
            continue
        version_marker = str(doc.get("openapi", ""))
        if not version_marker.startswith("3."):
            continue
        info = doc.get("info")
        if not isinstance(info, dict):
            continue
        title = str(info.get("title") or os.path.splitext(os.path.basename(path))[0])
        slug = _slugify(title)
        major, minor = _parse_semver(info.get("version"))

        arch_owner = info.get("x-arch-owner")
        if isinstance(arch_owner, str) and arch_owner.strip():
            owner = arch_owner
        else:
            owner = doc.get("x-component") or doc.get("x-owner")
            if not isinstance(owner, str) or not owner.strip():
                owner = slug

        arch_port = info.get("x-arch-port")
        if isinstance(arch_port, str) and arch_port.strip():
            port_id = arch_port
        else:
            port_id = doc.get("x-port-id")
            if not isinstance(port_id, str) or not port_id.strip():
                port_id = f"{slug}.prov"

        owner = owner.strip()
        port_id = port_id.strip()

        ports_by_id.setdefault(
            port_id, {"id": port_id, "owner": owner, "direction": "provided"}
        )
        contracts_by_port.setdefault(
            port_id,
            {"port": port_id, "name": slug, "major": major, "minor": minor},
        )

    return {
        "ports": [ports_by_id[key] for key in sorted(ports_by_id)],
        "portContracts": [contracts_by_port[key] for key in sorted(contracts_by_port)],
    }


def _main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Extract ports from OpenAPI specs")
    parser.add_argument("specs", nargs="+", help="OpenAPI spec files or directories")
    parser.add_argument("--out", help="Write JSON result to this path")
    args = parser.parse_args(argv)
    result = extract_openapi(args.specs)
    payload = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.out:
        with open(args.out, "w", encoding="utf-8") as handle:
            handle.write(payload)
    else:
        sys.stdout.write(payload)
    return 0


if __name__ == "__main__":
    raise SystemExit(_main())
