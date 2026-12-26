#!/usr/bin/env python3
"""Pure-Python Kubernetes manifest extractor (no PyYAML dependency).

Parses YAML and JSON manifests for Deployments, StatefulSets, Services,
NetworkPolicies and Namespaces and emits Architecture-compatible deployment
facts plus RuntimeObservation records.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
from typing import Any, Dict, Iterable, List, Optional, Sequence, Tuple

IGNORED_DIRS = {".git", "node_modules", ".lake", "target", "dist", "__pycache__"}
WORKLOAD_KINDS = {"Deployment", "StatefulSet"}
SUPPORTED_KINDS = WORKLOAD_KINDS | {"Service", "NetworkPolicy", "Namespace"}

_TOPOLOGY_KINDS = {
    "topology.kubernetes.io/region": "region",
    "failure-domain.beta.kubernetes.io/region": "region",
    "topology.kubernetes.io/zone": "zone",
    "failure-domain.beta.kubernetes.io/zone": "zone",
    "kubernetes.io/hostname": "node",
    "topology.kubernetes.io/node": "node",
    "cluster": "cluster",
}


# ---------------------------------------------------------------------------
# Minimal deterministic YAML subset parser
# ---------------------------------------------------------------------------


class _YamlLine:
    __slots__ = ("indent", "text", "raw")

    def __init__(self, indent: int, text: str, raw: str) -> None:
        self.indent = indent
        self.text = text
        self.raw = raw


def _strip_yaml_comment(line: str) -> str:
    in_single = False
    in_double = False
    escaped = False
    for index, char in enumerate(line):
        if in_double:
            if escaped:
                escaped = False
            elif char == "\\":
                escaped = True
            elif char == '"':
                in_double = False
            continue
        if in_single:
            if char == "'":
                in_single = False
            continue
        if char == '"':
            in_double = True
        elif char == "'":
            in_single = True
        elif char == "#" and (index == 0 or line[index - 1].isspace()):
            return line[:index]
    return line


def _split_key_value(text: str) -> Optional[Tuple[str, str]]:
    in_single = False
    in_double = False
    escaped = False
    depth = 0
    for index, char in enumerate(text):
        if in_double:
            if escaped:
                escaped = False
            elif char == "\\":
                escaped = True
            elif char == '"':
                in_double = False
            continue
        if in_single:
            if char == "'":
                in_single = False
            continue
        if char == '"':
            in_double = True
        elif char == "'":
            in_single = True
        elif char in "[{":
            depth += 1
        elif char in "]}":
            depth = max(0, depth - 1)
        elif char == ":" and depth == 0:
            if index + 1 == len(text) or text[index + 1].isspace():
                key = text[:index].strip()
                value = text[index + 1 :].strip()
                return key, value
    return None


def _split_flow_items(text: str) -> List[str]:
    items: List[str] = []
    current: List[str] = []
    in_single = False
    in_double = False
    escaped = False
    depth = 0
    for char in text:
        if in_double:
            current.append(char)
            if escaped:
                escaped = False
            elif char == "\\":
                escaped = True
            elif char == '"':
                in_double = False
            continue
        if in_single:
            current.append(char)
            if char == "'":
                in_single = False
            continue
        if char == '"':
            in_double = True
            current.append(char)
        elif char == "'":
            in_single = True
            current.append(char)
        elif char in "[{":
            depth += 1
            current.append(char)
        elif char in "]}":
            depth -= 1
            current.append(char)
        elif char == "," and depth == 0:
            items.append("".join(current).strip())
            current = []
        else:
            current.append(char)
    if "".join(current).strip():
        items.append("".join(current).strip())
    return items


def _parse_scalar(raw: str) -> Any:
    text = raw.strip()
    if text == "":
        return None
    if text.startswith("[") and text.endswith("]"):
        inner = text[1:-1].strip()
        if not inner:
            return []
        return [_parse_scalar(item) for item in _split_flow_items(inner)]
    if text.startswith("{") and text.endswith("}"):
        inner = text[1:-1].strip()
        if not inner:
            return {}
        result: Dict[str, Any] = {}
        for item in _split_flow_items(inner):
            pair = _split_key_value(item)
            if pair is None:
                if ":" in item:
                    key, value = item.split(":", 1)
                    result[_parse_scalar(key)] = _parse_scalar(value)
                continue
            key, value = pair
            result[str(_parse_scalar(key))] = _parse_scalar(value)
        return result
    if len(text) >= 2 and text[0] == '"' and text[-1] == '"':
        try:
            return json.loads(text)
        except ValueError:
            return text[1:-1]
    if len(text) >= 2 and text[0] == "'" and text[-1] == "'":
        return text[1:-1].replace("''", "'")
    lower = text.lower()
    if lower in ("null", "~"):
        return None
    if lower == "true":
        return True
    if lower == "false":
        return False
    if re.fullmatch(r"-?(?:0|[1-9][0-9]*)", text):
        try:
            return int(text)
        except ValueError:
            pass
    if re.fullmatch(r"-?(?:0|[1-9][0-9]*)\.[0-9]+", text):
        try:
            return float(text)
        except ValueError:
            pass
    return text


class _YamlParser:
    def __init__(self, lines: List[_YamlLine]) -> None:
        self.lines = lines
        self.index = 0

    def peek(self) -> Optional[_YamlLine]:
        if self.index < len(self.lines):
            return self.lines[self.index]
        return None

    def parse(self) -> Any:
        line = self.peek()
        if line is None:
            return None
        return self.parse_block(line.indent)

    def parse_block(self, indent: int) -> Any:
        line = self.peek()
        if line is None:
            return None
        if line.text.startswith("-") and (line.text == "-" or line.text.startswith("- ")):
            return self.parse_sequence(indent)
        return self.parse_mapping(indent)

    def parse_block_scalar(self, parent_indent: int, style: str) -> str:
        chunks: List[str] = []
        block_indent: Optional[int] = None
        while self.index < len(self.lines):
            line = self.lines[self.index]
            if line.indent <= parent_indent:
                break
            if block_indent is None:
                block_indent = line.indent
            chunks.append(line.raw[min(block_indent, len(line.raw)) :])
            self.index += 1
        if style.startswith(">"):
            return " ".join(part.strip() for part in chunks).strip()
        return "\n".join(chunks).rstrip("\n")

    def parse_mapping(self, indent: int) -> Dict[str, Any]:
        result: Dict[str, Any] = {}
        while True:
            line = self.peek()
            if line is None or line.indent < indent:
                break
            if line.indent > indent:
                # Unexpected deeper continuation; skip defensively.
                self.index += 1
                continue
            if line.text.startswith("-") and (
                line.text == "-" or line.text.startswith("- ")
            ):
                break
            pair = _split_key_value(line.text)
            if pair is None:
                self.index += 1
                continue
            key, value_text = pair
            key = str(_parse_scalar(key))
            self.index += 1
            if value_text in ("|", "|-", "|+", ">", ">-", ">+"):
                result[key] = self.parse_block_scalar(line.indent, value_text)
            elif value_text == "":
                next_line = self.peek()
                if next_line is not None and (
                    next_line.indent > indent
                    or (
                        next_line.indent == indent
                        and (
                            next_line.text == "-"
                            or next_line.text.startswith("- ")
                        )
                    )
                ):
                    result[key] = self.parse_block(next_line.indent)
                else:
                    result[key] = None
            else:
                result[key] = _parse_scalar(value_text)
        return result

    def parse_sequence(self, indent: int) -> List[Any]:
        result: List[Any] = []
        while True:
            line = self.peek()
            if line is None or line.indent < indent:
                break
            if line.indent != indent:
                break
            if not (
                line.text == "-" or line.text.startswith("- ")
            ):
                break
            raw = line.raw
            after_dash = raw[indent + 1 :]
            content_offset = len(after_dash) - len(after_dash.lstrip(" "))
            content = after_dash.lstrip(" ")
            self.index += 1
            if content == "":
                next_line = self.peek()
                if next_line is not None and next_line.indent > indent:
                    result.append(self.parse_block(next_line.indent))
                else:
                    result.append(None)
                continue

            virtual_indent = indent + 1 + content_offset
            if content.startswith("-") and (
                content == "-" or content.startswith("- ")
            ):
                start_index = self.index
                remainder = self._collect_child_lines(indent)
                synthetic = _YamlLine(virtual_indent, content, " " * virtual_indent + content)
                saved_lines = self.lines
                self.lines = [synthetic] + remainder
                self.index = 0
                result.append(self.parse_block(virtual_indent))
                self.lines = saved_lines
                self.index = start_index + len(remainder)
                continue

            pair = _split_key_value(content)
            if pair is not None:
                start_index = self.index
                remainder = self._collect_child_lines(indent)
                synthetic = _YamlLine(virtual_indent, content, " " * virtual_indent + content)
                saved_lines = self.lines
                self.lines = [synthetic] + remainder
                self.index = 0
                item = self.parse_block(virtual_indent)
                self.lines = saved_lines
                self.index = start_index + len(remainder)
                result.append(item)
            else:
                result.append(_parse_scalar(content))
        return result

    def _collect_child_lines(self, parent_indent: int) -> List[_YamlLine]:
        child: List[_YamlLine] = []
        while self.index < len(self.lines):
            line = self.lines[self.index]
            if line.indent <= parent_indent:
                break
            child.append(line)
            self.index += 1
        return child


def parse_yaml_documents(text: str) -> List[Any]:
    """Parse a multi-document YAML (or JSON) string into Python objects."""
    stripped = text.lstrip("\ufeff \t\r\n")
    if stripped.startswith("{") or stripped.startswith("["):
        try:
            data = json.loads(text)
        except ValueError:
            pass
        else:
            if isinstance(data, list):
                return data
            return [data]

    documents: List[Any] = []
    raw_doc: List[str] = []

    def flush() -> None:
        if not raw_doc:
            return
        parsed_lines: List[_YamlLine] = []
        for raw_line in raw_doc:
            expanded = raw_line.replace("\t", "    ")
            no_comment = _strip_yaml_comment(expanded)
            if not no_comment.strip():
                continue
            indent = len(no_comment) - len(no_comment.lstrip(" "))
            parsed_lines.append(
                _YamlLine(indent, no_comment.strip(), no_comment.rstrip())
            )
        raw_doc.clear()
        if not parsed_lines:
            return
        value = _YamlParser(parsed_lines).parse()
        if value is not None:
            documents.append(value)

    for line in text.splitlines():
        marker = line.strip()
        if marker == "---" or line.startswith("--- "):
            flush()
            if line.startswith("--- "):
                raw_doc.append(line[4:])
            continue
        if marker == "...":
            flush()
            continue
        raw_doc.append(line)
    flush()
    return documents


# ---------------------------------------------------------------------------
# Manifest loading helpers
# ---------------------------------------------------------------------------


def _expand_manifest_paths(paths: Sequence[str]) -> List[str]:
    files: List[str] = []
    for path in paths:
        if os.path.isdir(path):
            for root, dirs, names in os.walk(path):
                dirs[:] = sorted(d for d in dirs if d not in IGNORED_DIRS)
                for name in sorted(names):
                    if os.path.splitext(name)[1].lower() in (".yaml", ".yml", ".json"):
                        files.append(os.path.join(root, name))
        else:
            files.append(path)
    return sorted(dict.fromkeys(files))


def _load_documents(manifest_paths: Sequence[str]) -> List[Any]:
    docs: List[Any] = []
    for path in _expand_manifest_paths(manifest_paths):
        with open(path, "r", encoding="utf-8", errors="replace") as handle:
            text = handle.read()
        try:
            parsed = parse_yaml_documents(text)
        except Exception:
            parsed = []
        for doc in parsed:
            if not isinstance(doc, dict):
                continue
            if doc.get("kind") == "List" and isinstance(doc.get("items"), list):
                docs.extend(item for item in doc["items"] if isinstance(item, dict))
            else:
                docs.append(doc)
    return docs


# ---------------------------------------------------------------------------
# Extraction helpers
# ---------------------------------------------------------------------------


def _as_mapping(value: Any) -> Dict[str, Any]:
    return value if isinstance(value, dict) else {}


def _as_list(value: Any) -> List[Any]:
    return value if isinstance(value, list) else []


def _environment_kind(name: str) -> str:
    lowered = name.lower()
    if "prod" in lowered:
        return "production"
    if "stag" in lowered or lowered in ("stage", "preprod", "pre-production"):
        return "staging"
    return "development"


def _parse_image(image: str) -> Tuple[int, Optional[str]]:
    image = image.strip()
    digest: Optional[str] = None
    if "@" in image:
        image, digest_value = image.rsplit("@", 1)
        digest = digest_value.strip() or None
    tag = ""
    last_slash = image.rfind("/")
    last_colon = image.rfind(":")
    if last_colon > last_slash:
        tag = image[last_colon + 1 :]
    match = re.search(r"(\d+)", tag)
    version = int(match.group(1)) if match else 0
    return version, digest


def _component_for_workload(metadata: Dict[str, Any], name: str) -> str:
    labels = _as_mapping(metadata.get("labels"))
    for key in ("app.kubernetes.io/name", "app", "k8s-app"):
        value = labels.get(key)
        if isinstance(value, str) and value.strip():
            return value.strip()
    return name


def _primary_container(template_spec: Dict[str, Any], component: str) -> Dict[str, Any]:
    containers = [
        item for item in _as_list(template_spec.get("containers")) if isinstance(item, dict)
    ]
    for container in containers:
        if str(container.get("name", "")) == component:
            return container
    if containers:
        return containers[0]
    init_containers = [
        item
        for item in _as_list(template_spec.get("initContainers"))
        if isinstance(item, dict)
    ]
    return init_containers[0] if init_containers else {}


def _collect_topology_domains(
    metadata: Dict[str, Any],
    template_metadata: Dict[str, Any],
    template_spec: Dict[str, Any],
) -> List[Tuple[str, str]]:
    """Collect failure-domain placements from topology spreads, labels, selectors/affinity."""
    found: set[Tuple[str, str]] = set()
    kinds: set[str] = set()

    def inspect_labels(labels: Dict[str, Any]) -> None:
        for key, value in labels.items():
            if key in _TOPOLOGY_KINDS and value is not None:
                if isinstance(value, (str, int, float)):
                    found.add((str(value), _TOPOLOGY_KINDS[key]))
                    kinds.add(_TOPOLOGY_KINDS[key])

    inspect_labels(_as_mapping(metadata.get("labels")))
    inspect_labels(_as_mapping(metadata.get("annotations")))
    inspect_labels(_as_mapping(template_metadata.get("labels")))
    inspect_labels(_as_mapping(template_metadata.get("annotations")))
    node_selector = _as_mapping(template_spec.get("nodeSelector"))
    inspect_labels(node_selector)

    affinity = _as_mapping(template_spec.get("affinity"))
    node_affinity = _as_mapping(affinity.get("nodeAffinity"))
    required = _as_mapping(
        node_affinity.get("requiredDuringSchedulingIgnoredDuringExecution")
    )
    for term in _as_list(required.get("nodeSelectorTerms")):
        term_map = _as_mapping(term)
        for expression in _as_list(term_map.get("matchExpressions")):
            expr = _as_mapping(expression)
            key = expr.get("key")
            if key not in _TOPOLOGY_KINDS:
                continue
            for value in _as_list(expr.get("values")):
                if value is not None:
                    found.add((str(value), _TOPOLOGY_KINDS[key]))
                    kinds.add(_TOPOLOGY_KINDS[key])

    # topologySpreadConstraints name the topology key but not a concrete
    # value; fall back to the kind (zone/region/node) when no label pins one.
    for constraint in _as_list(template_spec.get("topologySpreadConstraints")):
        key = _as_mapping(constraint).get("topologyKey")
        if key in _TOPOLOGY_KINDS:
            kind = _TOPOLOGY_KINDS[key]
            if kind not in kinds:
                found.add((kind, kind))
    return sorted(found)


def extract_k8s(
    paths: Sequence[str], collected_at: int = 0
) -> Tuple[dict, List[dict]]:
    """Extract Architecture deployment facts and RuntimeObservation records."""
    if isinstance(paths, str):
        paths = [paths]
    docs = _load_documents(paths)

    environments: Dict[str, str] = {}
    components: set[str] = set()
    deployment_units: set[str] = set()
    placements: set[Tuple[str, str]] = set()
    environment_units: set[Tuple[str, str]] = set()
    failure_domains: Dict[str, str] = {}
    unit_domains: set[Tuple[str, str]] = set()
    replica_map: Dict[str, int] = {}
    artifacts: Dict[str, Tuple[int, Optional[str]]] = {}
    observations: List[dict] = []

    for doc in docs:
        if not isinstance(doc, dict):
            continue
        kind = doc.get("kind")
        if kind not in SUPPORTED_KINDS:
            continue
        metadata = _as_mapping(doc.get("metadata"))
        name = metadata.get("name")
        namespace = metadata.get("namespace") or "default"
        if not isinstance(namespace, str):
            namespace = "default"
        if kind == "Namespace":
            if isinstance(name, str) and name.strip():
                environments[name.strip()] = _environment_kind(name.strip())
            continue
        if kind in ("Service", "NetworkPolicy"):
            # Parsed and accepted; no standalone architecture entity is emitted.
            continue
        if not isinstance(name, str) or not name.strip():
            continue

        spec = _as_mapping(doc.get("spec"))
        template = _as_mapping(spec.get("template"))
        template_metadata = _as_mapping(template.get("metadata"))
        template_spec = _as_mapping(template.get("spec"))
        unit = name.strip()
        env_id = namespace.strip()
        component = _component_for_workload(metadata, unit)

        environments.setdefault(env_id, _environment_kind(env_id))
        components.add(component)
        deployment_units.add(unit)
        placements.add((component, unit))
        environment_units.add((unit, env_id))

        replicas_raw = spec.get("replicas", 1)
        try:
            replicas = max(0, int(replicas_raw)) if replicas_raw is not None else 1
        except (TypeError, ValueError):
            replicas = 1
        replica_map[component] = max(replica_map.get(component, 0), replicas)

        container = _primary_container(template_spec, component)
        image = container.get("image")
        version, digest = _parse_image(image) if isinstance(image, str) else (0, None)
        previous = artifacts.get(component)
        if previous is None or version > previous[0]:
            artifacts[component] = (version, digest)
        elif version == previous[0] and previous[1] is None and digest is not None:
            artifacts[component] = (version, digest)

        observations.append(
            {
                "component": component,
                "unit": unit,
                "artifactVersion": version,
                "environment": env_id,
                "digest": digest,
                "source": "k8s-extractor",
                "collectedAt": collected_at,
            }
        )

        for domain_id, domain_kind in _collect_topology_domains(
            metadata, template_metadata, template_spec
        ):
            failure_domains.setdefault(domain_id, domain_kind)
            unit_domains.add((unit, domain_id))

    result = {
        "components": sorted(components),
        "deploymentUnits": sorted(deployment_units),
        "placements": [
            {"component": component, "unit": unit}
            for component, unit in sorted(placements)
        ],
        "environments": [
            {"id": env_id, "kind": environments[env_id]}
            for env_id in sorted(environments)
        ],
        "environmentUnits": [
            {"unit": unit, "environment": env_id}
            for unit, env_id in sorted(environment_units)
        ],
        "failureDomains": [
            {"id": domain_id, "kind": failure_domains[domain_id]}
            for domain_id in sorted(failure_domains)
        ],
        "unitDomains": [
            {"unit": unit, "domain": domain_id}
            for unit, domain_id in sorted(unit_domains)
        ],
        "replicaPolicies": [
            {"component": component, "minReplicas": replica_map[component]}
            for component in sorted(replica_map)
        ],
        "componentArtifacts": [
            {
                "component": component,
                "version": artifacts[component][0],
                "digest": artifacts[component][1],
            }
            for component in sorted(artifacts)
        ],
    }

    # Deduplicate observations deterministically.
    unique_obs: Dict[Tuple[Any, ...], dict] = {}
    for obs in observations:
        key = (
            obs["component"],
            obs["unit"],
            obs["artifactVersion"],
            obs["environment"],
            obs["digest"],
        )
        unique_obs.setdefault(key, obs)
    sorted_obs = [unique_obs[key] for key in sorted(unique_obs)]
    return result, sorted_obs


def _main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Extract architecture facts from Kubernetes YAML")
    parser.add_argument("manifests", nargs="*", help="Manifest files or directories")
    parser.add_argument("--out", help="Write architecture JSON to this path")
    parser.add_argument(
        "--observations-out", help="Write RuntimeObservation JSON array to this path"
    )
    parser.add_argument(
        "--collected-at", type=int, default=0, help="Observation timestamp (UNIX seconds)"
    )
    args = parser.parse_args(argv)
    if not args.manifests:
        parser.error("at least one manifest path is required")

    arch, observations = extract_k8s(args.manifests, args.collected_at)
    arch_payload = json.dumps(arch, indent=2, sort_keys=True) + "\n"
    obs_payload = json.dumps(observations, indent=2, sort_keys=True) + "\n"
    if args.out:
        with open(args.out, "w", encoding="utf-8") as handle:
            handle.write(arch_payload)
    else:
        sys.stdout.write(arch_payload)
    if args.observations_out:
        with open(args.observations_out, "w", encoding="utf-8") as handle:
            handle.write(obs_payload)
    return 0


if __name__ == "__main__":
    raise SystemExit(_main())
