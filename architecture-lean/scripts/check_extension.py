#!/usr/bin/env python3
"""Validate structural invariants that every library extension must preserve.

Run from anywhere:
    python3 architecture-lean/scripts/check_extension.py architecture-lean

Checks:
- forbidden proof shortcuts via check_forbidden.py;
- every Architecture field has a default (existing witnesses stay valid);
- KernelAxiom constructors, kernelAxioms, checkAxiom, and labels agree;
- consistency and independence theorems exist for the kernel;
- every independence theorem independent_<axiom> exists;
- every Lean module under Architecture/ is reachable from Architecture.lean;
- JSON schemas cover exactly the Architecture and TradeStudy fields;
- schema required fields match fields without defaults;
- every example fixture is exercised by scripts/verify.sh.
"""
from __future__ import annotations

import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent
ERRORS: list[str] = []
NOTES: list[str] = []


def err(message: str) -> None:
    ERRORS.append(message)


def read(path: Path) -> str:
    try:
        return path.read_text(encoding="utf-8")
    except FileNotFoundError:
        err(f"missing file: {path.relative_to(ROOT)}")
        return ""


def strip_line_comments(text: str) -> str:
    return "\n".join(line.split("--", 1)[0] for line in text.splitlines())


def structure_fields(path: Path, name: str) -> dict[str, bool]:
    """Return {field: has_default} for a Lean structure."""
    text = read(path)
    match = re.search(rf"^structure {re.escape(name)}\b.*?\bwhere\s*\n(.*?)(?=^\S|\Z)", text, re.M | re.S)
    if not match:
        err(f"structure {name} not found in {path.relative_to(ROOT)}")
        return {}
    fields: dict[str, bool] = {}
    for raw in match.group(1).splitlines():
        line = raw.split("--", 1)[0].rstrip()
        if not line.strip() or line.strip().startswith("/-") or line.strip().startswith("deriving"):
            continue
        field = re.match(r"^\s{2}([A-Za-z_][A-Za-z0-9_']*)\s*:\s+(.*)$", line)
        if field:
            fields[field.group(1)] = ":=" in field.group(2)
    if not fields:
        err(f"no fields parsed from structure {name}")
    return fields


def block(text: str, start: str, stop_pattern: str = r"\n(?:def|theorem|structure|inductive|namespace|end)\b") -> str:
    idx = text.find(start)
    if idx < 0:
        return ""
    rest = text[idx + len(start):]
    stop = re.search(stop_pattern, rest, re.M)
    return rest[: stop.start()] if stop else rest


def main() -> int:
    # 1. Forbidden proof shortcuts.
    checker = Path(__file__).resolve().parent / "check_forbidden.py"
    proc = subprocess.run([sys.executable, str(checker), str(ROOT)], text=True, capture_output=True)
    if proc.returncode != 0:
        err("forbidden proof shortcut scan failed:\n" + (proc.stdout + proc.stderr).strip())
    else:
        NOTES.append(proc.stdout.strip().splitlines()[-1])

    # 2. Architecture fields must all be defaulted so previous witnesses remain values.
    arch_fields = structure_fields(ROOT / "Architecture/Kernel/Syntax.lean", "Architecture")
    missing_defaults = [name for name, has_default in arch_fields.items() if not has_default]
    if missing_defaults:
        err("Architecture fields without defaults (breaks existing witnesses): " + ", ".join(missing_defaults))
    else:
        NOTES.append(f"Architecture fields: {len(arch_fields)} (all defaulted)")

    # 3. KernelAxiom constructors and exhaustive tables.
    axiom_text = strip_line_comments(read(ROOT / "Architecture/Kernel/Axioms.lean"))
    ind_match = re.search(r"^inductive KernelAxiom\b.*?\bwhere\s*\n(.*?)^\s*deriving\b", axiom_text, re.M | re.S)
    ctor_names: list[str] = []
    if not ind_match:
        err("could not parse inductive KernelAxiom")
    else:
        ctor_names = re.findall(r"^\s*\|\s*([A-Za-z_][A-Za-z0-9_']*)\s*$", ind_match.group(1), re.M)
    if not ctor_names:
        err("no KernelAxiom constructors parsed")

    axioms_match = re.search(r"^def kernelAxioms\s*:\s*List KernelAxiom\s*:=\s*\[(.*?)\]", axiom_text, re.M | re.S)
    list_names = re.findall(r"\.([A-Za-z_][A-Za-z0-9_']*)", axioms_match.group(1)) if axioms_match else []
    if list_names != ctor_names:
        err(f"kernelAxioms list != KernelAxiom constructors (constructors={ctor_names}, list={list_names})")
    elif len(set(list_names)) != len(list_names):
        err("kernelAxioms contains duplicates")
    else:
        NOTES.append(f"kernelAxioms matches {len(ctor_names)} constructors")

    check_block = block(axiom_text, "def checkAxiom")
    check_names = re.findall(r"^\s*\|\s*\.([A-Za-z_][A-Za-z0-9_']*)\s*,", check_block, re.M)
    if set(check_names) != set(ctor_names) or len(check_names) != len(ctor_names):
        err(f"checkAxiom cases do not match KernelAxiom constructors (cases={check_names})")

    label_block = block(axiom_text, "def KernelAxiom.label")
    label_names = re.findall(r"^\s*\|\s*\.([A-Za-z_][A-Za-z0-9_']*)\s*=>", label_block, re.M)
    if set(label_names) != set(ctor_names) or len(label_names) != len(ctor_names):
        err(f"KernelAxiom.label cases do not match KernelAxiom constructors (cases={label_names})")

    # 4. Consistency and independence obligations.
    consistency = read(ROOT / "Architecture/Kernel/Consistency.lean")
    for theorem in ("kernel_consistent", "kernel_consistent_no_violations"):
        if not re.search(rf"^theorem {theorem}\b", consistency, re.M):
            err(f"missing consistency theorem: {theorem}")
    independence = read(ROOT / "Architecture/Kernel/Independence.lean")
    for theorem in ("kernel_independent", "removing_any_axiom_enlarges_models"):
        if not re.search(rf"^theorem {theorem}\b", independence, re.M):
            err(f"missing independence theorem: {theorem}")
    for name in ctor_names:
        if not re.search(rf"^theorem independent_{re.escape(name)}\b", independence, re.M):
            err(f"missing theorem independent_{name} : Independent .{name}")
    if ctor_names and not any(e.startswith("missing theorem independent_") for e in ERRORS):
        NOTES.append(f"independence theorems present for all {len(ctor_names)} axioms")

    # 5. Every Architecture/*.lean module must be reachable from Architecture.lean.
    modules: dict[str, Path] = {}
    for path in sorted((ROOT / "Architecture").rglob("*.lean")):
        mod = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        modules[mod] = path
    graph: dict[str, list[str]] = {}
    for mod, path in [("Architecture", ROOT / "Architecture.lean"), *modules.items()]:
        graph[mod] = re.findall(r"^import\s+(Architecture(?:\.[A-Za-z0-9_']+)*)\s*$", read(path), re.M)
    seen = {"Architecture"}
    stack = ["Architecture"]
    while stack:
        cur = stack.pop()
        for nxt in graph.get(cur, []):
            if nxt not in seen:
                seen.add(nxt)
                stack.append(nxt)
    unimported = sorted(set(modules) - seen)
    if unimported:
        err("Lean modules not imported from Architecture.lean: " + ", ".join(unimported))
    else:
        NOTES.append(f"all {len(modules)} Architecture modules reachable from Architecture.lean")

    # 6. JSON schema field coverage and required fields.
    def check_schema(schema_path: Path, struct_path: Path, struct_name: str) -> None:
        try:
            schema = json.loads(read(schema_path))
        except json.JSONDecodeError as exc:
            err(f"{schema_path.relative_to(ROOT)} is not valid JSON: {exc}")
            return
        fields = structure_fields(struct_path, struct_name)
        props = set(schema.get("properties", {}).keys()) - {"$schema"}
        expected = set(fields.keys())
        if props != expected:
            err(
                f"{schema_path.relative_to(ROOT)} properties mismatch for {struct_name}: "
                f"missing={sorted(expected - props)}, extra={sorted(props - expected)}"
            )
        required = set(schema.get("required", []))
        expected_required = {name for name, has_default in fields.items() if not has_default}
        if required != expected_required:
            err(
                f"{schema_path.relative_to(ROOT)} required mismatch for {struct_name}: "
                f"missing={sorted(expected_required - required)}, extra={sorted(required - expected_required)}"
            )
        if props == expected and required == expected_required:
            NOTES.append(f"{schema_path.name}: {len(fields)} fields match {struct_name}")

    check_schema(
        ROOT / "schema/architecture.schema.json",
        ROOT / "Architecture/Kernel/Syntax.lean",
        "Architecture",
    )
    check_schema(
        ROOT / "schema/trade-study.schema.json",
        ROOT / "Architecture/Semantics/Tradeoffs.lean",
        "TradeStudy",
    )

    # 7. Fixtures must be exercised by scripts/verify.sh.
    verify = read(ROOT / "scripts/verify.sh") + read(ROOT / "scripts/check_schemas.py")
    fixture_dir = ROOT / "examples"
    if fixture_dir.is_dir():
        unexercised = [
            path.name
            for path in sorted(fixture_dir.glob("*.json"))
            if path.name not in verify
        ]
        if unexercised:
            err("example fixtures not referenced in verification scripts: " + ", ".join(unexercised))
        else:
            NOTES.append(f"all {len(list(fixture_dir.glob('*.json')))} example fixtures are exercised by verification scripts")

    # 8. Axiom audit must mention core consistency and independence theorems.
    audit = read(ROOT / "scripts/AxiomAudit.lean")
    for name in ("kernel_consistent", "kernel_independent", "removing_any_axiom_enlarges_models"):
        if f"#print axioms {name}" not in audit:
            err(f"scripts/AxiomAudit.lean missing #print axioms {name}")

    print(f"Extension invariants checked for {ROOT}:")
    for note in NOTES:
        print(f"  ok  {note}")
    if ERRORS:
        print(f"\n{len(ERRORS)} extension invariant error(s):")
        for message in ERRORS:
            print(f"  FAIL {message}")
        return 1
    print("\nAll extension invariants passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
