#!/usr/bin/env python3
"""Independent JSON Schema (Draft 2020-12 subset) validation for Verifiable Architecture.

Validates example fixtures against checked-in schemas and exercises the compiled
CLI to verify that emitted reports, errors, baselines, and integration formats
match their published contracts. No third-party Python packages are required.
"""
from __future__ import annotations

import json
import re
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SCHEMA_DIR = ROOT / "schema"
EXAMPLES = ROOT / "examples"
BASE_URL = "https://raw.githubusercontent.com/ydnba-codes/verifiable-architecture/main/architecture-lean/schema/"
SCHEMAS: dict[str, dict] = {}
ERRORS: list[str] = []
CHECKS = 0


def load_schemas() -> None:
    for path in sorted(SCHEMA_DIR.glob("*.schema.json")):
        schema = json.loads(path.read_text(encoding="utf-8"))
        sid = schema.get("$id", path.name)
        SCHEMAS[sid] = schema
        SCHEMAS[path.name] = schema


def resolve(ref: str, current: dict) -> tuple[dict, str | None]:
    if ref.startswith("#"):
        base = current
        frag = ref
    elif "#" in ref:
        url, frag = ref.split("#", 1)
        frag = "#" + frag
        base = SCHEMAS.get(url)
        if base is None:
            raise KeyError(f"unresolved schema ref: {ref}")
    else:
        base = SCHEMAS.get(ref)
        frag = None
        if base is None:
            raise KeyError(f"unresolved schema ref: {ref}")
    target = base
    if frag and frag.startswith("#/"):
        for part in frag[2:].split("/"):
            part = part.replace("~1", "/").replace("~0", "~")
            target = target[part]
    return target, (base.get("$id") if isinstance(base, dict) else None)


def type_matches(value, t: str) -> bool:
    if t == "null":
        return value is None
    if t == "boolean":
        return isinstance(value, bool)
    if t == "integer":
        return isinstance(value, int) and not isinstance(value, bool)
    if t == "number":
        return isinstance(value, (int, float)) and not isinstance(value, bool)
    if t == "string":
        return isinstance(value, str)
    if t == "array":
        return isinstance(value, list)
    if t == "object":
        return isinstance(value, dict)
    raise ValueError(f"unsupported schema type: {t}")


def validate(instance, schema: dict, path: str = "$", root: dict | None = None) -> list[str]:
    root = root or schema
    errors: list[str] = []
    if "$ref" in schema:
        target, _ = resolve(schema["$ref"], root)
        return validate(instance, target, path, root)
    if "allOf" in schema:
        for sub in schema["allOf"]:
            errors += validate(instance, sub, path, root)
    if "anyOf" in schema:
        if not any(not validate(instance, sub, path, root) for sub in schema["anyOf"]):
            errors.append(f"{path}: does not match anyOf")
    if "oneOf" in schema:
        matches = sum(1 for sub in schema["oneOf"] if not validate(instance, sub, path, root))
        if matches != 1:
            errors.append(f"{path}: expected exactly one oneOf match, got {matches}")
    if "const" in schema and instance != schema["const"]:
        errors.append(f"{path}: expected const {schema['const']!r}, got {instance!r}")
    if "enum" in schema and instance not in schema["enum"]:
        errors.append(f"{path}: {instance!r} not in enum {schema['enum']!r}")
    if "type" in schema:
        types = schema["type"] if isinstance(schema["type"], list) else [schema["type"]]
        if not any(type_matches(instance, t) for t in types):
            errors.append(f"{path}: expected type {types}, got {type(instance).__name__}")
            return errors
    if isinstance(instance, str):
        if "pattern" in schema and re.search(schema["pattern"], instance) is None:
            errors.append(f"{path}: {instance!r} does not match pattern {schema['pattern']!r}")
    if isinstance(instance, int) and not isinstance(instance, bool):
        if "minimum" in schema and instance < schema["minimum"]:
            errors.append(f"{path}: {instance} < minimum {schema['minimum']}")
        if "maximum" in schema and instance > schema["maximum"]:
            errors.append(f"{path}: {instance} > maximum {schema['maximum']}")
    if isinstance(instance, list):
        if "items" in schema:
            for i, item in enumerate(instance):
                errors += validate(item, schema["items"], f"{path}[{i}]", root)
    if isinstance(instance, dict):
        props = schema.get("properties", {})
        for req in schema.get("required", []):
            if req not in instance:
                errors.append(f"{path}: missing required property {req!r}")
        if schema.get("additionalProperties") is False:
            extra = sorted(set(instance) - set(props))
            for key in extra:
                errors.append(f"{path}: additional property {key!r} is not allowed")
        for key, value in instance.items():
            if key in props:
                errors += validate(value, props[key], f"{path}.{key}", root)
    return errors


def check(condition: bool, message: str) -> None:
    global CHECKS
    CHECKS += 1
    if not condition:
        ERRORS.append(message)


def expect_schema(name: str, instance, schemas: list[str], valid: bool, label: str) -> None:
    for sname in schemas:
        schema = SCHEMAS[sname]
        errs = validate(instance, schema)
        check((not errs) == valid, f"{label}: expected valid={valid} against {sname}, errors={errs[:5]}")


def run_cli(args: list[str], stdin: str | None = None) -> subprocess.CompletedProcess:
    candidates = [ROOT / ".lake/build/bin/architecture-check", ROOT / ".lake/build/bin/architecture-check.exe"]
    binary = next((p for p in candidates if p.exists()), None)
    if binary is None:
        raise FileNotFoundError(f"missing built CLI under .lake/build/bin; run lake build architecture-check")
    return subprocess.run([str(binary), *args], cwd=ROOT, input=stdin, text=True, capture_output=True)


def validate_cli() -> None:
    # Architecture gate reports.
    for fixture, extra, exit_code, label in [
        ("verified_architecture.json", ["--strict", "--as-of", "100"], 0, "strict verified architecture"),
        ("invalid_architecture.json", ["--as-of", "100"], 1, "invalid architecture"),
        ("minimal_architecture.json", ["--minimal", "--as-of", "10"], 0, "minimal architecture"),
        ("typo_unknown_field.json", ["--strict", "--as-of", "100"], 4, "typo unknown field"),
        ("verified_architecture.json", ["--policy", "examples/custom_policy.json", "--as-of", "100"], 1, "custom policy"),
    ]:
        proc = run_cli(["validate-architecture", f"examples/{fixture}", *extra])
        check(proc.returncode == exit_code, f"CLI {label}: exit {proc.returncode} != {exit_code}; stderr={proc.stderr[:200]}")
        if exit_code in (0, 1):
            try:
                data = json.loads(proc.stdout)
            except Exception as exc:
                ERRORS.append(f"CLI {label}: stdout not JSON: {exc}; {proc.stdout[:200]}")
                continue
            errs = validate(data, SCHEMAS["architecture-report.schema.json"])
            check(not errs, f"CLI {label}: report schema errors={errs[:8]}")
        else:
            check(proc.stdout.strip() == "", f"CLI {label}: decode/usage error must not print to stdout")
            try:
                data = json.loads(proc.stderr)
                errs = validate(data, SCHEMAS["error.schema.json"])
                check(not errs, f"CLI {label}: error schema errors={errs[:8]}")
                check(data.get("error", {}).get("code") == "DECODE_ERROR", f"CLI {label}: expected DECODE_ERROR")
            except Exception as exc:
                ERRORS.append(f"CLI {label}: stderr not JSON error envelope: {exc}; {proc.stderr[:200]}")

    # Pretty, SARIF, JUnit outputs.
    proc = run_cli(["validate-architecture", "examples/invalid_architecture.json", "--as-of", "100", "--format", "pretty"])
    check(proc.returncode == 1 and "REJECTED" in proc.stdout and "policyViolations" in proc.stdout, "pretty format did not render a rejected summary")
    proc = run_cli(["validate-architecture", "examples/invalid_architecture.json", "--as-of", "100", "--format", "sarif"])
    check(proc.returncode == 1, f"SARIF exit {proc.returncode}")
    try:
        sarif = json.loads(proc.stdout)
        check(sarif.get("version") == "2.1.0", "SARIF version is not 2.1.0")
        check(isinstance(sarif.get("runs"), list) and len(sarif["runs"]) == 1, "SARIF must contain one run")
        run = sarif["runs"][0]
        check(run.get("tool", {}).get("driver", {}).get("name") == "architecture-check", "SARIF driver name")
        check(len(run.get("results", [])) >= 1, "SARIF results missing")
    except Exception as exc:
        ERRORS.append(f"SARIF parse error: {exc}; {proc.stdout[:200]}")
    proc = run_cli(["validate-architecture", "examples/invalid_architecture.json", "--as-of", "100", "--format", "junit"])
    check(proc.returncode == 1, f"JUnit exit {proc.returncode}")
    try:
        tree = ET.fromstring(proc.stdout)
        check(tree.tag == "testsuite", "JUnit root must be testsuite")
        check(tree.attrib.get("failures") == "1", "JUnit must report one failure")
    except Exception as exc:
        ERRORS.append(f"JUnit parse error: {exc}; {proc.stdout[:200]}")

    # Trade-study reports.
    for fixture, extra, exit_code, label in [
        ("verified_trade_study.json", ["--strict", "--as-of", "100"], 0, "strict verified trade"),
        ("minimal_trade_study.json", ["--as-of", "10"], 0, "minimal trade"),
        ("duplicate_option_trade_study.json", ["--as-of", "100"], 1, "duplicate options trade"),
    ]:
        proc = run_cli(["validate-trade", f"examples/{fixture}", *extra])
        check(proc.returncode == exit_code, f"CLI {label}: exit {proc.returncode} != {exit_code}; stderr={proc.stderr[:200]}")
        try:
            data = json.loads(proc.stdout)
            errs = validate(data, SCHEMAS["trade-report.schema.json"])
            check(not errs, f"CLI {label}: report schema errors={errs[:8]}")
        except Exception as exc:
            ERRORS.append(f"CLI {label}: invalid JSON stdout: {exc}; {proc.stdout[:200]}")

    # Reconcile reports.
    for obs, exit_code, label in [
        ("runtime_observations.json", 0, "clean reconcile"),
        ("runtime_observations_drifted.json", 1, "drifted reconcile"),
    ]:
        proc = run_cli(["reconcile-architecture", "examples/verified_architecture.json", f"examples/{obs}", "--strict", "--as-of", "100"])
        check(proc.returncode == exit_code, f"CLI {label}: exit {proc.returncode} != {exit_code}; stderr={proc.stderr[:200]}")
        try:
            data = json.loads(proc.stdout)
            errs = validate(data, SCHEMAS["reconcile-report.schema.json"])
            check(not errs, f"CLI {label}: report schema errors={errs[:8]}")
            check(data.get("clean") == (exit_code == 0), f"CLI {label}: clean flag mismatch")
        except Exception as exc:
            ERRORS.append(f"CLI {label}: invalid JSON stdout: {exc}; {proc.stdout[:200]}")

    # Baseline write/apply round trip.
    with tempfile.TemporaryDirectory() as td:
        baseline = Path(td) / "baseline.json"
        # Build a policy-only failure fixture without touching examples.
        data = json.loads((EXAMPLES / "verified_architecture.json").read_text())
        data["assessments"][0].pop("expiresAt", None)
        bad = Path(td) / "expired.json"
        bad.write_text(json.dumps(data, indent=2) + "\n")
        proc = run_cli(["validate-architecture", str(bad), "--strict", "--as-of", "100", "--write-baseline", str(baseline)])
        check(proc.returncode == 0, f"write-baseline should accept baseline for policy-only failure; got {proc.returncode}, {proc.stderr[:200]}")
        if proc.returncode in (0, 1):
            rep = json.loads(proc.stdout)
            errs = validate(rep, SCHEMAS["architecture-report.schema.json"])
            check(not errs, f"write-baseline report schema errors={errs[:8]}")
        check(baseline.exists(), "write-baseline did not create file")
        if baseline.exists():
            bdata = json.loads(baseline.read_text())
            errs = validate(bdata, SCHEMAS["baseline.schema.json"])
            check(not errs, f"baseline schema errors={errs[:8]}")
            proc = run_cli(["validate-architecture", str(bad), "--strict", "--as-of", "100", "--baseline", str(baseline)])
            check(proc.returncode == 0, f"baseline apply should accept grandfathered failure; got {proc.returncode}, {proc.stderr[:200]}")
            if proc.returncode in (0, 1):
                rep = json.loads(proc.stdout)
                check(rep.get("baselineApplied") is True and rep.get("baselinedFindings", 0) >= 1, "baseline metadata missing")

        # Unknown key with allow-unknown opt-out must then be semantically handled (not rejected by schema guard).
        proc = run_cli(["validate-architecture", "examples/typo_unknown_field.json", "--strict", "--as-of", "100", "--allow-unknown-fields"])
        check(proc.returncode == 1, f"--allow-unknown-fields should reach policy failure; got {proc.returncode}")

        # Real waivers suppress matching policy findings; missing required fields fail closed.
        waived = json.loads((EXAMPLES / "verified_architecture.json").read_text())
        waived["assessments"][0].pop("expiresAt", None)
        waived["waivers"] = [{
            "id": "w-evidence-expiry",
            "subject": "checkout-latency",
            "owner": "team-compliance",
            "reason": "CI migration window",
            "expiresAt": 200,
            "rule": "evidenceWithoutExpiry",
        }]
        waived_path = Path(td) / "waived.json"
        waived_path.write_text(json.dumps(waived, indent=2) + "\n")
        proc = run_cli(["validate-architecture", str(waived_path), "--strict", "--as-of", "100"])
        check(proc.returncode == 0, f"active matching waiver should suppress violation; got {proc.returncode}; {proc.stdout[:300]} {proc.stderr[:200]}")
        if proc.returncode in (0, 1):
            rep = json.loads(proc.stdout)
            check(rep.get("waivedPolicyViolationCount") == 1, "waived policy count should be 1")
            check(len(rep.get("waivedPolicyViolations", [])) == 1, "waivedPolicyViolations should contain the suppressed violation")
        waived["waivers"][0]["rule"] = "selfConnector"
        waived_path.write_text(json.dumps(waived, indent=2) + "\n")
        proc = run_cli(["validate-architecture", str(waived_path), "--strict", "--as-of", "100"])
        check(proc.returncode == 1, "waiver with non-matching rule must not suppress evidence violation")

        # Evidence binding fields are required by strict policy.
        unbound = json.loads((EXAMPLES / "verified_architecture.json").read_text())
        unbound["assessments"][0].pop("commit", None)
        unbound_path = Path(td) / "unbound.json"
        unbound_path.write_text(json.dumps(unbound, indent=2) + "\n")
        proc = run_cli(["validate-architecture", str(unbound_path), "--strict", "--as-of", "100"])
        check(proc.returncode == 1, "missing evidence commit must fail strict policy")
        if proc.returncode == 1:
            rep = json.loads(proc.stdout)
            check(any("unboundEvidence" in json.dumps(v) for v in rep.get("policyViolations", [])), "unboundEvidence missing")

        # Basic CLI error contract: malformed (4), unreadable (3), usage (2).
        for args, code, errcode, label in [
            (["validate-architecture", "examples/malformed.json", "--as-of", "100"], 4, "DECODE_ERROR", "malformed JSON"),
            (["validate-architecture", "examples/does-not-exist.json", "--as-of", "100"], 3, "IO_ERROR", "unreadable file"),
            (["validate-architecture", "examples/verified_architecture.json"], 2, "USAGE_ERROR", "missing --as-of"),
            (["validate-architecture", "examples/verified_architecture.json", "--as-of", "100", "--bogus"], 2, "USAGE_ERROR", "unknown option"),
        ]:
            proc = run_cli(args)
            check(proc.returncode == code, f"{label}: exit {proc.returncode} != {code}; stderr={proc.stderr[:200]}")
            check(proc.stdout.strip() == "", f"{label}: errors must go to stderr")
            try:
                err = json.loads(proc.stderr)
                check(not validate(err, SCHEMAS["error.schema.json"]), f"{label}: error envelope schema invalid")
                check(err.get("error", {}).get("code") == errcode, f"{label}: expected error code {errcode}")
            except Exception as exc:
                ERRORS.append(f"{label}: stderr not JSON: {exc}; {proc.stderr[:200]}")

        # Freshness and partial-placement failures.
        stale = json.loads((EXAMPLES / "runtime_observations.json").read_text())
        for o in stale:
            o["collectedAt"] = 50
        stale_path = Path(td) / "stale.json"
        stale_path.write_text(json.dumps(stale, indent=2) + "\n")
        proc = run_cli(["reconcile-architecture", "examples/verified_architecture.json", str(stale_path), "--strict", "--as-of", "100", "--max-observation-age", "10"])
        check(proc.returncode == 1, "stale observations must fail reconciliation")
        if proc.returncode == 1:
            rep = json.loads(proc.stdout)
            check(any("staleObservation" in json.dumps(i) for i in rep.get("issues", [])), "staleObservation issue missing")
        partial = stale[:1]
        partial_path = Path(td) / "partial.json"
        partial_path.write_text(json.dumps(partial, indent=2) + "\n")
        proc = run_cli(["reconcile-architecture", "examples/verified_architecture.json", str(partial_path), "--strict", "--as-of", "100"])
        check(proc.returncode == 1, "partial placements must fail reconciliation")
        if proc.returncode == 1:
            rep = json.loads(proc.stdout)
            check(any("missingPlacement" in json.dumps(i) for i in rep.get("issues", [])), "missingPlacement issue missing")

        # Init produces a standard-accepted model.
        init_path = Path(td) / "init.json"
        proc = run_cli(["init", "--output", str(init_path)])
        check(proc.returncode == 0 and init_path.exists(), "init failed")
        if init_path.exists():
            errs = validate(json.loads(init_path.read_text()), SCHEMAS["architecture.schema.json"])
            check(not errs, f"init output schema errors={errs[:8]}")
            proc = run_cli(["validate-architecture", str(init_path), "--as-of", "10"])
            check(proc.returncode == 0, f"init output rejected by standard gate: {proc.stdout[:300]}")

        # 200-component generated model: schema + CLI scale and timing smoke.
        n = 200
        large = {
            "$schema": "https://raw.githubusercontent.com/ydnba-codes/verifiable-architecture/main/architecture-lean/schema/architecture.schema.json",
            "components": [f"c{i}" for i in range(n)],
            "componentOwners": [{"subject": f"c{i}", "owner": "team"} for i in range(n)],
            "deploymentUnits": ["prod"],
            "placements": [{"component": f"c{i}", "unit": "prod"} for i in range(n)],
            "goals": [{"id": "g", "priority": "critical"}],
            "goalOwners": [{"subject": "g", "owner": "team"}],
            "scenarios": [{"id": "s", "goal": "g"}],
            "fitnessFunctions": [{"id": "f", "scenario": "s", "kind": "test"}],
            "assessments": [{"scenario": "s", "verdict": "pass", "source": "ci", "artifactVersion": 1, "recordedAt": 0}],
            "principals": [{"id": "team", "kind": "team"}],
            "evidenceSources": [{"id": "ci", "kind": "test"}],
            "modelVersion": 1,
            "asOf": 10,
        }
        errs = validate(large, SCHEMAS["architecture.schema.json"])
        check(not errs, f"large generated model schema errors={errs[:8]}")
        large_path = Path(td) / "large.json"
        large_path.write_text(json.dumps(large) + "\n")
        import time
        started = time.monotonic()
        proc = run_cli(["validate-architecture", str(large_path), "--minimal", "--as-of", "10"])
        elapsed = time.monotonic() - started
        check(proc.returncode == 0, f"large 200-component model should pass minimal gate; got {proc.returncode}: {proc.stderr[:200]}")
        check(elapsed < 5.0, f"large 200-component CLI check took {elapsed:.2f}s (budget 5s)")
        if proc.returncode == 0:
            rep = json.loads(proc.stdout)
            check(len(validate(rep, SCHEMAS["architecture-report.schema.json"])) == 0, "large model report schema invalid")

        # stdin, flag order, help/version, explain, show-policy.
        proc = run_cli(["validate-architecture", "--strict", "--as-of", "100", "examples/verified_architecture.json"])
        check(proc.returncode == 0, "flags before file should work")
        proc = run_cli(["validate-architecture", "-", "--strict", "--as-of", "100"], stdin=(EXAMPLES / "verified_architecture.json").read_text())
        check(proc.returncode == 0, "stdin input should work")
        proc = run_cli(["--help"])
        check(proc.returncode == 0 and "usage:" in proc.stdout and proc.stderr == "", "--help must exit 0 on stdout")
        proc = run_cli(["--version"])
        check(proc.returncode == 0 and "1.0.0" in proc.stdout, "--version failed")
        proc = run_cli(["explain", "selfConnector"])
        check(proc.returncode == 0 and "waiver" in proc.stdout, "explain failed")
        proc = run_cli(["show-policy", "--strict"])
        check(proc.returncode == 0, "show-policy failed")
        if proc.returncode == 0:
            errs = validate(json.loads(proc.stdout), SCHEMAS["policy-profile.schema.json"])
            check(not errs, f"show-policy schema errors={errs[:8]}")


def validate_examples() -> None:
    load_schema = lambda name: json.loads((EXAMPLES / name).read_text(encoding="utf-8"))
    for name in ["verified_architecture.json", "invalid_architecture.json", "minimal_architecture.json"]:
        expect_schema("architecture.schema.json", load_schema(name), ["architecture.schema.json"], True, name)
    for name in ["schema_invalid_assessment.json", "typo_unknown_field.json"]:
        expect_schema("architecture.schema.json", load_schema(name), ["architecture.schema.json"], False, name)
    for name in ["verified_trade_study.json", "minimal_trade_study.json", "duplicate_option_trade_study.json"]:
        expect_schema("trade-study.schema.json", load_schema(name), ["trade-study.schema.json"], True, name)
    for name in ["schema_invalid_trade_study.json", "schema_invalid_variant.json"]:
        expect_schema("trade-study.schema.json", load_schema(name), ["trade-study.schema.json"], False, name)
    for name in ["runtime_observations.json", "runtime_observations_drifted.json"]:
        expect_schema("runtime-observations.schema.json", load_schema(name), ["runtime-observations.schema.json"], True, name)
    expect_schema("policy-profile.schema.json", load_schema("custom_policy.json"), ["policy-profile.schema.json"], True, "custom_policy.json")
    # Schema meta-integrity: every $ref resolves.
    for schema in SCHEMAS.values():
        def walk(node, root):
            if isinstance(node, dict):
                if "$ref" in node:
                    try:
                        resolve(node["$ref"], root)
                    except Exception as exc:
                        ERRORS.append(f"unresolved $ref in {root.get('$id', '?')}: {node['$ref']}: {exc}")
                for value in node.values():
                    walk(value, root)
            elif isinstance(node, list):
                for value in node:
                    walk(value, root)
        if isinstance(schema, dict) and "$schema" in schema:
            walk(schema, schema)


def main() -> int:
    try:
        load_schemas()
        validate_examples()
        validate_cli()
    except Exception as exc:
        ERRORS.append(f"fatal schema check error: {type(exc).__name__}: {exc}")
    if ERRORS:
        print(f"schema check FAILED ({len(ERRORS)} errors, {CHECKS} checks):")
        for e in ERRORS[:80]:
            print(" -", e)
        return 1
    print(f"schema check passed: {CHECKS} fixture/CLI/schema assertions")
    return 0


if __name__ == "__main__":
    sys.exit(main())
