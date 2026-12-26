#!/usr/bin/env python3
"""Deterministic, zero-dependency source-code extractor for architecture facts.

Scans a repository for TypeScript/JavaScript, Python, Rust and Go sources and
extracts modules, internal module dependencies, data stores/accesses, and
explicit architecture annotations.  The result uses only keys from the
Verifiable Architecture ``Architecture`` schema.
"""

from __future__ import annotations

import argparse
import ast
import json
import os
import posixpath
import re
import sys
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

IGNORED_DIRS = {
    ".git",
    "node_modules",
    ".lake",
    "target",
    "dist",
    "__pycache__",
}

LANGUAGE_BY_EXT = {
    ".ts": "ts",
    ".tsx": "ts",
    ".js": "ts",
    ".mjs": "ts",
    ".py": "python",
    ".rs": "rust",
    ".go": "go",
}

MANIFEST_NAMES = {"pyproject.toml", "package.json", "Cargo.toml", "go.mod"}

_ANNOTATION_RE = re.compile(
    r"@arch-(component|store-read|store-write|port-provided|port-required)"
    r"\s+([A-Za-z0-9_.\-/:]+)"
)

_SQL_TABLE = r"([`\"\[]?[A-Za-z_][A-Za-z0-9_$]*(?:\.[A-Za-z_][A-Za-z0-9_$]*)?[`\"\]]?)"
_SQL_SELECT_RE = re.compile(r"\bSELECT\b[^;]{0,500}?\bFROM\s+" + _SQL_TABLE, re.I)
_SQL_INSERT_RE = re.compile(r"\bINSERT\s+INTO\s+" + _SQL_TABLE, re.I)
_SQL_UPDATE_RE = re.compile(r"\bUPDATE\s+" + _SQL_TABLE + r"(?=\s+SET\b)", re.I)
_SQL_DELETE_RE = re.compile(r"\bDELETE\s+FROM\s+" + _SQL_TABLE, re.I)


# ---------------------------------------------------------------------------
# Filesystem helpers
# ---------------------------------------------------------------------------


def _iter_repo_files(repo_dir: str) -> List[Tuple[str, str]]:
    """Return (repo-relative POSIX path, absolute path) sorted deterministically."""
    result: List[Tuple[str, str]] = []
    for root, dirs, files in os.walk(repo_dir):
        dirs[:] = sorted(d for d in dirs if d not in IGNORED_DIRS)
        for filename in sorted(files):
            full = os.path.join(root, filename)
            rel = os.path.relpath(full, repo_dir).replace(os.sep, "/")
            result.append((rel, full))
    result.sort(key=lambda item: item[0])
    return result


def _read_text(path: str) -> str:
    with open(path, "r", encoding="utf-8", errors="replace") as handle:
        return handle.read()


def _slug(value: str) -> str:
    value = re.sub(r"[^A-Za-z0-9]+", "-", value.strip().lower()).strip("-")
    return value or "root"


# ---------------------------------------------------------------------------
# Manifest metadata and module-root discovery
# ---------------------------------------------------------------------------


def _toml_value(text: str, section: str, key: str) -> Optional[str]:
    current = ""
    for raw_line in text.splitlines():
        line = raw_line.split("#", 1)[0].strip()
        if not line:
            continue
        if line.startswith("[") and line.endswith("]"):
            current = line.strip("[]").strip()
            continue
        if current != section or "=" not in line:
            continue
        left, right = line.split("=", 1)
        if left.strip() != key:
            continue
        right = right.strip()
        match = re.match(r'^["\']([^"\']*)["\']', right)
        if match:
            return match.group(1)
        return right
    return None


def _manifest_metadata(rel: str, full: str) -> Dict[str, str]:
    """Return metadata names extracted from a module manifest."""
    base = posixpath.basename(rel)
    text = _read_text(full)
    meta: Dict[str, str] = {}
    if base == "package.json":
        try:
            data = json.loads(text)
            name = data.get("name")
            if isinstance(name, str) and name.strip():
                meta["package_name"] = name.strip()
        except (ValueError, TypeError):
            pass
    elif base == "pyproject.toml":
        name = _toml_value(text, "project", "name") or _toml_value(
            text, "tool.poetry", "name"
        )
        if name:
            meta["package_name"] = name.strip()
    elif base == "Cargo.toml":
        name = _toml_value(text, "package", "name")
        if name:
            meta["crate_name"] = name.strip()
    elif base == "go.mod":
        for raw_line in text.splitlines():
            line = raw_line.split("//", 1)[0].strip()
            if line.startswith("module "):
                meta["module_path"] = line[len("module ") :].strip()
                break
    return meta


def _module_id_from_manifest(base: str, meta: Dict[str, str], repo_dir: str) -> str:
    if base == "package.json" and meta.get("package_name"):
        return _slug(meta["package_name"].split("/")[-1])
    if base == "Cargo.toml" and meta.get("crate_name"):
        return _slug(meta["crate_name"])
    if base == "go.mod" and meta.get("module_path"):
        return _slug(meta["module_path"].rstrip("/").split("/")[-1])
    if base == "pyproject.toml" and meta.get("package_name"):
        return _slug(meta["package_name"])
    return _slug(os.path.basename(os.path.abspath(repo_dir)))


def _discover_module_roots(
    all_files: Sequence[Tuple[str, str]],
    source_files: Sequence[Tuple[str, str, str]],
    repo_dir: str,
) -> Tuple[List[Tuple[str, str]], Dict[str, Dict[str, str]]]:
    """Discover explicit module roots.

    Roots come from manifest files (``pyproject.toml``, ``package.json``,
    ``Cargo.toml``, ``go.mod``) and top-level Python packages (``__init__.py``)
    not already inside a manifest root.  Remaining source files fall back to
    their top-level directory (or file stem for root-level files).
    """
    manifest_by_dir: Dict[str, List[Tuple[str, Dict[str, str]]]] = {}
    for rel, full in all_files:
        base = posixpath.basename(rel)
        if base not in MANIFEST_NAMES:
            continue
        directory = posixpath.dirname(rel) or "."
        manifest_by_dir.setdefault(directory, []).append(
            (base, _manifest_metadata(rel, full))
        )

    candidates: Dict[str, str] = {}
    manifest_meta_by_dir: Dict[str, List[Tuple[str, Dict[str, str]]]] = {}
    for directory in sorted(manifest_by_dir):
        entries = sorted(manifest_by_dir[directory], key=lambda item: item[0])
        manifest_meta_by_dir[directory] = entries
        base, meta = entries[0]
        if directory == ".":
            candidates[directory] = _module_id_from_manifest(base, meta, repo_dir)
        else:
            candidates[directory] = posixpath.basename(directory)

    # Add top-level Python packages not already under a manifest root.
    manifest_dirs = sorted(candidates.keys(), key=len, reverse=True)
    init_dirs = set()
    for rel, _full, lang in source_files:
        if lang == "python" and posixpath.basename(rel) == "__init__.py":
            init_dirs.add(posixpath.dirname(rel))
    for pkg_dir in sorted(init_dirs):
        if not pkg_dir or pkg_dir == ".":
            continue
        parent = posixpath.dirname(pkg_dir)
        if parent and any(
            rel == posixpath.join(parent, "__init__.py") for rel, _f, _l in source_files
        ):
            continue  # nested package; top-level package is the root
        covered = any(
            root_dir == "."
            or pkg_dir == root_dir
            or pkg_dir.startswith(root_dir + "/")
            for root_dir in manifest_dirs
        )
        if covered:
            continue
        candidates.setdefault(pkg_dir, posixpath.basename(pkg_dir))

    # Disambiguate colliding basenames deterministically.
    by_id: Dict[str, List[str]] = {}
    for directory, module_id in candidates.items():
        by_id.setdefault(module_id, []).append(directory)
    for module_id, dirs in list(by_id.items()):
        if len(dirs) > 1:
            for directory in dirs:
                if directory == ".":
                    candidates[directory] = module_id + "-root"
                else:
                    candidates[directory] = directory.replace("/", "-")

    roots = sorted(
        ((directory, module_id) for directory, module_id in candidates.items()),
        key=lambda item: len(item[0]),
        reverse=True,
    )

    # Collect import aliases per module root.
    aliases: Dict[str, Dict[str, str]] = {
        "python": {},
        "js": {},
        "rust": {},
        "go": {},
    }
    dir_to_id = dict(candidates)
    for module_id in set(candidates.values()):
        aliases["python"][module_id] = module_id
        aliases["python"][module_id.replace("-", "_")] = module_id
        aliases["js"][module_id] = module_id
        aliases["rust"][module_id] = module_id
        aliases["rust"][module_id.replace("-", "_")] = module_id

    for directory, entries in manifest_meta_by_dir.items():
        module_id = dir_to_id.get(directory)
        if not module_id:
            continue
        for base, meta in entries:
            if base == "package.json" and meta.get("package_name"):
                aliases["js"][meta["package_name"]] = module_id
            elif base == "Cargo.toml" and meta.get("crate_name"):
                crate = meta["crate_name"]
                aliases["rust"][crate] = module_id
                aliases["rust"][crate.replace("-", "_")] = module_id
            elif base == "go.mod" and meta.get("module_path"):
                aliases["go"][meta["module_path"].rstrip("/")] = module_id
            elif base == "pyproject.toml" and meta.get("package_name"):
                pkg = meta["package_name"].replace("-", "_")
                aliases["python"][pkg] = module_id

    return roots, aliases


def _module_for_path(rel: str, roots: Sequence[Tuple[str, str]]) -> str:
    normalized = rel.strip("/")
    for root_dir, module_id in roots:
        if root_dir == ".":
            return module_id
        if normalized == root_dir or normalized.startswith(root_dir + "/"):
            return module_id
    parts = normalized.split("/") if normalized else []
    if not parts:
        return "root"
    if len(parts) == 1:
        return os.path.splitext(parts[0])[0] or "root"
    if parts[0] == "src" and len(parts) >= 3:
        return parts[1]
    return parts[0]


# ---------------------------------------------------------------------------
# Import resolution
# ---------------------------------------------------------------------------


def _resolve_python_absolute(
    module: Optional[str],
    module_ids: Set[str],
    aliases: Dict[str, str],
) -> Optional[str]:
    if not module:
        return None
    parts = module.split(".")
    for candidate in (module, parts[0], parts[0].replace("-", "_")):
        if candidate in aliases:
            return aliases[candidate]
        if candidate in module_ids:
            return candidate
    return None


def _resolve_python_relative(
    source_rel: str,
    level: int,
    module: Optional[str],
    file_module: Dict[str, str],
    roots: Sequence[Tuple[str, str]],
) -> Optional[str]:
    base = posixpath.dirname(source_rel)
    for _ in range(max(0, level - 1)):
        base = posixpath.dirname(base)
    parts = [p for p in (module or "").split(".") if p]
    target = posixpath.normpath(posixpath.join(base, *parts)) if parts else base
    if target == ".":
        target = ""
    if target == ".." or target.startswith("../"):
        return None
    candidates = []
    if target:
        candidates.extend([target + ".py", target + "/__init__.py", target])
    else:
        candidates.append("__init__.py")
    for candidate in candidates:
        if candidate in file_module:
            return file_module[candidate]
    if target:
        return _module_for_path(target, roots)
    return None


def _python_dependencies(
    text: str,
    source_rel: str,
    source_module: str,
    file_module: Dict[str, str],
    module_ids: Set[str],
    aliases: Dict[str, str],
    roots: Sequence[Tuple[str, str]],
) -> Set[str]:
    targets: Set[str] = set()

    def add(target: Optional[str]) -> None:
        if target and target in module_ids and target != source_module:
            targets.add(target)

    try:
        tree = ast.parse(text, filename=source_rel)
    except SyntaxError:
        for match in re.finditer(
            r"(?m)^\s*import\s+([A-Za-z_][\w.]*)", text
        ):
            add(
                _resolve_python_absolute(
                    match.group(1).split(",")[0].strip(), module_ids, aliases
                )
            )
        for match in re.finditer(
            r"(?m)^\s*from\s+([A-Za-z_][\w.]*)\s+import\b", text
        ):
            add(_resolve_python_absolute(match.group(1), module_ids, aliases))
        return targets

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                add(_resolve_python_absolute(alias.name, module_ids, aliases))
        elif isinstance(node, ast.ImportFrom):
            if node.level and node.level > 0:
                target = _resolve_python_relative(
                    source_rel, node.level, node.module, file_module, roots
                )
                if target is None and node.module is None:
                    for alias in node.names:
                        add(
                            _resolve_python_relative(
                                source_rel, node.level, alias.name, file_module, roots
                            )
                        )
                else:
                    add(target)
            else:
                add(_resolve_python_absolute(node.module, module_ids, aliases))
    return targets


def _resolve_js_relative(
    source_rel: str,
    spec: str,
    file_module: Dict[str, str],
    roots: Sequence[Tuple[str, str]],
) -> Optional[str]:
    base = posixpath.dirname(source_rel)
    target = posixpath.normpath(posixpath.join(base, spec))
    if target == ".." or target.startswith("../"):
        return None
    candidates = [target]
    for ext in (".ts", ".tsx", ".js", ".mjs"):
        candidates.append(target + ext)
        candidates.append(target + "/index" + ext)
    for candidate in candidates:
        if candidate in file_module:
            return file_module[candidate]
    compact = posixpath.normpath(target.rstrip("/"))
    if compact in ("", "."):
        return None
    return _module_for_path(compact, roots)


def _resolve_js_spec(
    spec: str,
    source_rel: str,
    source_module: str,
    file_module: Dict[str, str],
    module_ids: Set[str],
    aliases: Dict[str, str],
    roots: Sequence[Tuple[str, str]],
) -> Optional[str]:
    if spec.startswith("."):
        return _resolve_js_relative(source_rel, spec, file_module, roots)
    for alias in sorted(aliases, key=len, reverse=True):
        if spec == alias or spec.startswith(alias + "/"):
            return aliases[alias]
    for module_id in sorted(module_ids, key=len, reverse=True):
        if spec == module_id or spec.startswith(module_id + "/"):
            return module_id
    return None


def _js_dependencies(
    text: str,
    source_rel: str,
    source_module: str,
    file_module: Dict[str, str],
    module_ids: Set[str],
    aliases: Dict[str, str],
    roots: Sequence[Tuple[str, str]],
) -> Set[str]:
    specs: Set[str] = set()
    patterns = (
        re.compile(r"\bfrom\s*['\"]([^'\"]+)['\"]"),
        re.compile(r"\bimport\s*['\"]([^'\"]+)['\"]"),
        re.compile(r"\brequire\s*\(\s*['\"]([^'\"]+)['\"]\s*\)"),
    )
    for pattern in patterns:
        for match in pattern.finditer(text):
            specs.add(match.group(1))
    targets: Set[str] = set()
    for spec in specs:
        target = _resolve_js_spec(
            spec, source_rel, source_module, file_module, module_ids, aliases, roots
        )
        if target and target in module_ids and target != source_module:
            targets.add(target)
    return targets


def _rust_dependencies(
    text: str,
    source_module: str,
    module_ids: Set[str],
    aliases: Dict[str, str],
) -> Set[str]:
    targets: Set[str] = set()

    def add(target: Optional[str]) -> None:
        if target and target in module_ids and target != source_module:
            targets.add(target)

    def resolve_head(head: str, segments: Sequence[str]) -> Optional[str]:
        if head == "crate":
            if len(segments) > 1:
                candidate = segments[1]
                if candidate in module_ids:
                    return candidate
            return None
        if head in ("self", "super"):
            return None
        if head in aliases:
            return aliases[head]
        normalized = head.replace("-", "_")
        if normalized in aliases:
            return aliases[normalized]
        if head in module_ids:
            return head
        return None

    for match in re.finditer(
        r"(?m)^\s*(?:pub(?:\([^)]*\))?\s+)?use\s+([^;]+);", text
    ):
        expr = match.group(1).strip().lstrip(":")
        # Handle leading brace groups e.g. use {a, b};
        if expr.startswith("{"):
            inner = expr.strip("{}")
            for item in inner.split(","):
                head = item.strip().split("::")[0].strip()
                add(resolve_head(head, [head]))
            continue
        segments = [seg.strip() for seg in expr.split("::") if seg.strip()]
        if not segments:
            continue
        head = segments[0].split()[0]
        add(resolve_head(head, segments))

    for match in re.finditer(
        r"(?m)^\s*(?:pub(?:\([^)]*\))?\s+)?mod\s+([A-Za-z_][A-Za-z0-9_]*)\s*;",
        text,
    ):
        add(match.group(1))
    return targets


def _strip_c_style_comments(text: str) -> str:
    text = re.sub(r"/\*.*?\*/", " ", text, flags=re.S)
    text = re.sub(r"//[^\n]*", " ", text)
    return text


def _go_dependencies(
    text: str,
    source_module: str,
    module_ids: Set[str],
    aliases: Dict[str, str],
) -> Set[str]:
    cleaned = _strip_c_style_comments(text)
    imports: Set[str] = set()
    for match in re.finditer(r"\bimport\s*\((.*?)\)", cleaned, flags=re.S):
        for spec in re.findall(r"[\"`]([^\"`]+)[\"`]", match.group(1)):
            imports.add(spec)
    for match in re.finditer(
        r'(?m)^\s*import\s+(?:[A-Za-z_.][\w.]*\s+)?["`]([^"`]+)["`]', cleaned
    ):
        imports.add(match.group(1))

    targets: Set[str] = set()
    alias_items = sorted(aliases.items(), key=lambda item: len(item[0]), reverse=True)
    for spec in sorted(imports):
        target = None
        for path, module_id in alias_items:
            if spec == path or spec.startswith(path + "/"):
                target = module_id
                break
        if target is None:
            tail = spec.rstrip("/").split("/")[-1]
            if tail in module_ids:
                target = tail
        if target and target in module_ids and target != source_module:
            targets.add(target)
    return targets


# ---------------------------------------------------------------------------
# Annotations and SQL accesses
# ---------------------------------------------------------------------------


def _clean_table_name(raw: str) -> str:
    return raw.strip().strip("`\"[]")


def _collect_accesses(
    texts: Dict[str, str],
    file_module: Dict[str, str],
) -> Tuple[Set[str], Set[str], Set[Tuple[str, str]], Set[Tuple[str, str]], Set[str], Set[Tuple[str, str, str]]]:
    stores: Set[str] = set()
    reads: Set[Tuple[str, str]] = set()
    writes: Set[Tuple[str, str]] = set()
    components: Set[str] = set()
    ports: Set[Tuple[str, str, str]] = set()

    for rel in sorted(texts):
        text = texts[rel]
        module_id = file_module.get(rel, _module_for_path(rel, []))
        found_components = [m.group(2) for m in _ANNOTATION_RE.finditer(text) if m.group(1) == "component"]
        components.update(found_components)
        default_subject = found_components[0] if found_components else module_id

        active = default_subject
        active_by_line: List[str] = []
        for line in text.splitlines():
            for match in _ANNOTATION_RE.finditer(line):
                kind, value = match.group(1), match.group(2)
                if kind == "component":
                    components.add(value)
                    active = value
                elif kind == "store-read":
                    stores.add(value)
                    reads.add((active, value))
                elif kind == "store-write":
                    stores.add(value)
                    writes.add((active, value))
                elif kind == "port-provided":
                    ports.add((value, active, "provided"))
                elif kind == "port-required":
                    ports.add((value, active, "required"))
            active_by_line.append(active)

        def subject_at(pos: int) -> str:
            if not active_by_line:
                return default_subject
            line_idx = text.count("\n", 0, pos)
            if line_idx >= len(active_by_line):
                line_idx = len(active_by_line) - 1
            return active_by_line[line_idx]

        for match in _SQL_SELECT_RE.finditer(text):
            store = _clean_table_name(match.group(1))
            if store:
                stores.add(store)
                reads.add((subject_at(match.start()), store))

        for match in _SQL_INSERT_RE.finditer(text):
            store = _clean_table_name(match.group(1))
            if store:
                stores.add(store)
                writes.add((subject_at(match.start()), store))

        for match in _SQL_UPDATE_RE.finditer(text):
            store = _clean_table_name(match.group(1))
            if store:
                stores.add(store)
                writes.add((subject_at(match.start()), store))

        for match in _SQL_DELETE_RE.finditer(text):
            store = _clean_table_name(match.group(1))
            if store:
                stores.add(store)
                writes.add((subject_at(match.start()), store))

    return stores, reads, writes, components, ports


# ---------------------------------------------------------------------------
# Public API
# ---------------------------------------------------------------------------


def extract_code(repo_dir: str) -> dict:
    """Extract deterministic architecture facts from a repository."""
    repo_dir = os.path.abspath(repo_dir)
    all_files = _iter_repo_files(repo_dir)
    source_files: List[Tuple[str, str, str]] = []
    for rel, full in all_files:
        lang = LANGUAGE_BY_EXT.get(os.path.splitext(rel)[1].lower())
        if lang:
            source_files.append((rel, full, lang))

    roots, aliases = _discover_module_roots(all_files, source_files, repo_dir)

    file_module: Dict[str, str] = {}
    texts: Dict[str, str] = {}
    file_lang: Dict[str, str] = {}
    for rel, full, lang in source_files:
        file_module[rel] = _module_for_path(rel, roots)
        texts[rel] = _read_text(full)
        file_lang[rel] = lang
    module_ids = set(file_module.values())

    dependencies: Set[Tuple[str, str]] = set()
    for rel in sorted(texts):
        lang = file_lang[rel]
        source_module = file_module[rel]
        text = texts[rel]
        if lang == "python":
            for target in _python_dependencies(
                text,
                rel,
                source_module,
                file_module,
                module_ids,
                aliases["python"],
                roots,
            ):
                dependencies.add((source_module, target))
        elif lang == "ts":
            for target in _js_dependencies(
                text,
                rel,
                source_module,
                file_module,
                module_ids,
                aliases["js"],
                roots,
            ):
                dependencies.add((source_module, target))
        elif lang == "rust":
            for target in _rust_dependencies(
                text, source_module, module_ids, aliases["rust"]
            ):
                dependencies.add((source_module, target))
        elif lang == "go":
            for target in _go_dependencies(
                text, source_module, module_ids, aliases["go"]
            ):
                dependencies.add((source_module, target))

    stores, reads, writes, components, ports = _collect_accesses(texts, file_module)

    # Keep one deterministic port record per port id.
    port_by_id: Dict[str, Tuple[str, str, str]] = {}
    for port_id, owner, direction in sorted(ports):
        port_by_id.setdefault(port_id, (port_id, owner, direction))

    return {
        "modules": [{"id": module_id} for module_id in sorted(module_ids)],
        "moduleDependencies": [
            {"source": source, "target": target}
            for source, target in sorted(dependencies)
        ],
        "stores": [{"id": store} for store in sorted(stores)],
        "reads": [
            {"reader": reader, "store": store}
            for reader, store in sorted(reads)
        ],
        "writes": [
            {"writer": writer, "store": store}
            for writer, store in sorted(writes)
        ],
        "components": sorted(components),
        "ports": [
            {"id": port_id, "owner": owner, "direction": direction}
            for port_id, owner, direction in (
                port_by_id[key] for key in sorted(port_by_id)
            )
        ],
    }


def _main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Extract architecture facts from source code")
    parser.add_argument("repo_dir", help="Repository directory to scan")
    parser.add_argument("--out", help="Write JSON result to this path")
    args = parser.parse_args(argv)

    result = extract_code(args.repo_dir)
    payload = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.out:
        with open(args.out, "w", encoding="utf-8") as handle:
            handle.write(payload)
    else:
        sys.stdout.write(payload)
    return 0


if __name__ == "__main__":
    raise SystemExit(_main())
