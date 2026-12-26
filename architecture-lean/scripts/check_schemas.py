#!/usr/bin/env python3
"""Independent JSON Schema (Draft 2020-12 subset) validation for Verifiable Architecture.

Validates example fixtures against checked-in schemas and exercises the compiled
CLI to verify that emitted reports, errors, baselines, and integration formats
match their published contracts. No third-party Python packages are required.
"""
from __future__ import annotations

import hashlib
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


def check_sarif_document(sarif: dict, label: str) -> list:
    """Validate shared SARIF 2.1.0 invariants; return the results list ([] on structural failure)."""
    check(sarif.get("version") == "2.1.0", f"{label}: SARIF version is not 2.1.0")
    runs = sarif.get("runs")
    check(isinstance(runs, list) and len(runs) == 1, f"{label}: SARIF must contain one run")
    if not isinstance(runs, list) or len(runs) != 1:
        return []
    run = runs[0]
    check(run.get("tool", {}).get("driver", {}).get("name") == "architecture-check", f"{label}: SARIF driver name")
    results = run.get("results", [])
    check(isinstance(results, list), f"{label}: SARIF results must be a list")
    if not isinstance(results, list):
        return []
    rule_ids = [r.get("ruleId", "") for r in results]
    check(all(rid.startswith(("validation/", "policy/", "diagnostic/")) for rid in rule_ids),
          f"{label}: SARIF ruleIds not fine-grained: {rule_ids}")
    check(all(isinstance(r.get("partialFingerprints"), dict)
              and isinstance(r["partialFingerprints"].get("verifiableArchitecture/v1"), str)
              and bool(r["partialFingerprints"]["verifiableArchitecture/v1"]) for r in results),
          f"{label}: every SARIF result must carry partialFingerprints verifiableArchitecture/v1")
    check(all(r.get("level") in ("error", "warning") for r in results),
          f"{label}: SARIF levels must be error/warning: {[r.get('level') for r in results]}")
    if "validation/kernelAxiom" in rule_ids:
        check("diagnostic/axiomViolation" not in rule_ids,
              f"{label}: SARIF duplicates kernel axiom as diagnostic/axiomViolation: {rule_ids}")
    driver_rules = [x.get("id") for x in run.get("tool", {}).get("driver", {}).get("rules", [])]
    check(len(driver_rules) == len(set(driver_rules)),
          f"{label}: SARIF driver rules not deduplicated: {driver_rules}")
    check(set(driver_rules) == set(rule_ids),
          f"{label}: SARIF driver rules {driver_rules} != emitted ruleIds {sorted(set(rule_ids))}")
    return results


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
        sarif_results = check_sarif_document(sarif, "SARIF invalid architecture")
        check(any(r.get("ruleId", "").startswith("policy/") for r in sarif_results), "SARIF missing policy/... ruleId")
        check(any(r.get("ruleId") == "diagnostic/crossOwnerRead" and r.get("level") == "warning" for r in sarif_results),
              "SARIF missing warning diagnostic/crossOwnerRead for invalid fixture")
        check(all(r.get("level") == "error" for r in sarif_results if r.get("ruleId") != "diagnostic/crossOwnerRead"),
              "SARIF blocking findings must be error-level")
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

        # SARIF respects --baseline: error-level results without it, none with a baseline-accepted run.
        proc = run_cli(["validate-architecture", str(bad), "--strict", "--as-of", "100", "--format", "sarif"])
        check(proc.returncode == 1, f"SARIF without baseline should reject; got {proc.returncode}")
        try:
            no_base_results = check_sarif_document(json.loads(proc.stdout), "SARIF baseline (no baseline)")
            check(any(r.get("level") == "error" for r in no_base_results), "SARIF without baseline must have error results")
            check(any(r.get("ruleId") == "policy/evidenceWithoutExpiry" for r in no_base_results),
                  f"SARIF without baseline missing policy/evidenceWithoutExpiry: {[r.get('ruleId') for r in no_base_results]}")
        except Exception as exc:
            ERRORS.append(f"SARIF baseline (no baseline) parse error: {exc}; {proc.stdout[:200]}")
        proc = run_cli(["validate-architecture", str(bad), "--strict", "--as-of", "100", "--baseline", str(baseline), "--format", "sarif"])
        check(proc.returncode == 0, f"SARIF with baseline should accept; got {proc.returncode}, {proc.stderr[:200]}")
        try:
            base_results = check_sarif_document(json.loads(proc.stdout), "SARIF baseline (baselined)")
            check(not [r for r in base_results if r.get("level") == "error"],
                  f"SARIF baseline-accepted run must have 0 error results: {base_results}")
        except Exception as exc:
            ERRORS.append(f"SARIF baseline (baselined) parse error: {exc}; {proc.stdout[:200]}")

        # Baseline schemaVersion is required by baseline.schema.json and must not be silently defaulted.
        no_version = Path(td) / "baseline-no-version.json"
        no_version.write_text(json.dumps({"entries": []}) + "\n")
        check(bool(validate({"entries": []}, SCHEMAS["baseline.schema.json"])), "baseline without schemaVersion must be schema-invalid")
        proc = run_cli(["validate-architecture", str(bad), "--strict", "--as-of", "100", "--baseline", str(no_version)])
        check(proc.returncode == 4, f"baseline without schemaVersion must be DECODE_ERROR (4); got {proc.returncode}")
        try:
            err = json.loads(proc.stderr)
            check(err.get("error", {}).get("code") == "DECODE_ERROR", "baseline without schemaVersion: expected DECODE_ERROR")
        except Exception as exc:
            ERRORS.append(f"baseline without schemaVersion: stderr not JSON: {exc}; {proc.stderr[:200]}")

        # componentArtifacts without digest decode cleanly (digest defaults to null).
        no_digest = json.loads((EXAMPLES / "verified_architecture.json").read_text())
        no_digest["componentArtifacts"] = [{"component": "web", "version": 1}, {"component": "orders", "version": 1}]
        check(not validate(no_digest, SCHEMAS["architecture.schema.json"]), "componentArtifacts without digest should be schema-valid")
        nd_path = Path(td) / "component_artifacts_no_digest.json"
        nd_path.write_text(json.dumps(no_digest, indent=2) + "\n")
        proc = run_cli(["validate-architecture", str(nd_path), "--strict", "--as-of", "100"])
        check(proc.returncode == 0, f"componentArtifacts without digest must decode and pass strict gate; got {proc.returncode}: {proc.stderr[:200]} {proc.stdout[:200]}")

        # Nested $schema inside a trade study (base architecture and variants) works cleanly.
        arch_schema_url = BASE_URL + "architecture.schema.json"
        nested_min = json.loads((EXAMPLES / "minimal_trade_study.json").read_text())
        nested_min["architecture"]["$schema"] = arch_schema_url
        check(not validate(nested_min, SCHEMAS["trade-study.schema.json"]), "nested $schema minimal trade should be schema-valid")
        nested_min_path = Path(td) / "nested_schema_minimal_trade.json"
        nested_min_path.write_text(json.dumps(nested_min, indent=2) + "\n")
        proc = run_cli(["validate-trade", str(nested_min_path), "--as-of", "10"])
        check(proc.returncode == 0, f"nested $schema minimal trade must decode and pass; got {proc.returncode}: {proc.stderr[:200]} {proc.stdout[:200]}")
        nested_verified = json.loads((EXAMPLES / "verified_trade_study.json").read_text())
        nested_verified["architecture"]["$schema"] = arch_schema_url
        for variant in nested_verified.get("variants", []):
            variant["architecture"]["$schema"] = arch_schema_url
        check(not validate(nested_verified, SCHEMAS["trade-study.schema.json"]), "nested $schema verified trade (incl. variants) should be schema-valid")
        nested_verified_path = Path(td) / "nested_schema_verified_trade.json"
        nested_verified_path.write_text(json.dumps(nested_verified, indent=2) + "\n")
        proc = run_cli(["validate-trade", str(nested_verified_path), "--strict", "--as-of", "100"])
        check(proc.returncode == 0, f"nested $schema verified trade must decode and pass; got {proc.returncode}: {proc.stderr[:200]} {proc.stdout[:200]}")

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

        # >100KB input: pure-Lean SHA-256 (inputSha256) must be fast and match hashlib.
        n_big = 3000
        big_model = {
            "$schema": "https://raw.githubusercontent.com/ydnba-codes/verifiable-architecture/main/architecture-lean/schema/architecture.schema.json",
            "components": [f"c{i}" for i in range(n_big)],
            "componentOwners": [{"subject": f"c{i}", "owner": "team"} for i in range(n_big)],
            "deploymentUnits": ["prod"],
            "placements": [{"component": f"c{i}", "unit": "prod"} for i in range(n_big)],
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
        big_text = json.dumps(big_model) + "\n"
        big_bytes = big_text.encode("utf-8")
        check(len(big_bytes) > 100_000, f"big SHA-256 fixture is only {len(big_bytes)} bytes (need >100KB)")
        big_path = Path(td) / "big_sha256.json"
        big_path.write_bytes(big_bytes)
        started = time.monotonic()
        proc = run_cli(["validate-architecture", str(big_path), "--minimal", "--as-of", "10"])
        elapsed_big = time.monotonic() - started
        check(proc.returncode == 0, f">100KB model should pass minimal gate; got {proc.returncode}: {proc.stderr[:200]}")
        check(elapsed_big < 5.0, f">100KB CLI check with SHA-256 took {elapsed_big:.2f}s (budget 5s)")
        if proc.returncode == 0:
            big_rep = json.loads(proc.stdout)
            expected_sha = hashlib.sha256(big_bytes).hexdigest()
            check(big_rep.get("inputSha256") == expected_sha,
                  f"inputSha256 {big_rep.get('inputSha256')!r} != hashlib.sha256 {expected_sha!r} for >100KB input")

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
        # explain --list: one code per line, exit 0, and every listed/required code is explainable.
        proc = run_cli(["explain", "--list"])
        check(proc.returncode == 0 and proc.stderr == "", f"explain --list must exit 0 on stdout; got {proc.returncode}: {proc.stderr[:200]}")
        listed = [line.strip() for line in proc.stdout.splitlines() if line.strip()]
        check(bool(listed), "explain --list printed no codes")
        check(all(len(code.split()) == 1 for code in listed), f"explain --list lines must be single codes: {listed[:5]}")
        check(len(listed) == len(set(listed)), "explain --list contains duplicate codes")
        policy_rules = [
            "ownerNotPrincipal", "missingDecisionRecord", "missingDecisionLink", "expiredWaiver",
            "retiredComponentInUse", "deprecatedWithoutReplacement", "incompleteMigration",
            "crossOwnerReadIssue", "layerViolation", "dependencyCycle", "missingPortContract",
            "incompatiblePortContract", "replicaDeficit", "separationViolation",
            "unitMissingEnvironment", "unitMissingFailureDomain",
            "productionEnvironmentWithoutFailureDomain", "dataAccessViolation",
            "unauthorizedCrossZone", "thresholdIssue", "selfConnector", "coverageShortfall",
            "evidenceWithoutExpiry", "unboundEvidence",
        ]
        check(len(policy_rules) == 24, "test fixture policy_rules must list all 24 rules")
        runtime_codes = [
            "unknownComponent", "unknownUnit", "unplacedObservation", "versionMismatch",
            "digestMismatch", "environmentMismatch", "missingPlacement", "missingComponent",
            "duplicateObservation", "conflictingObservation", "missingObservationSource",
            "missingObservationTimestamp", "futureObservation", "staleObservation",
        ]
        check(len(runtime_codes) == 14, "test fixture runtime_codes must list all 14 constructors")
        validation_kinds = ["kernelAxiom", "duplicateEntity", "danglingReference", "invalidConstraint"]
        kernel_names = [
            "uniqueIds", "componentOwner", "interfaceValidity", "dataSovereignty", "deploymentTotal",
            "goalOwner", "goalMeasurable", "verificationGrounded", "decisionOwner", "substantive",
        ]
        kernel_labels = [
            "unique-identifiers", "component-ownership", "interface-validity", "data-sovereignty",
            "deployment-totality", "goal-ownership", "goal-measurability", "verification-grounding",
            "decision-ownership", "substantive-description",
        ]
        issue_codes = ["axiomViolation", "evidenceConflict", "goalViolated", "goalUnverified", "crossOwnerRead"]
        trade_codes = [
            "architecture", "duplicateOption", "unknownSatisfiedGoal", "duplicateSatisfiedGoal",
            "chosenNotFound", "duplicateGoalWeight", "unknownWeightedGoal", "duplicateWeightedOption",
            "unknownWeightedOption", "unknownScoreGoal", "invalidScoreInterval", "duplicateVariant",
            "unknownVariant", "missingVariant", "variantArchitecture", "variantSatisfactionMismatch",
            "invalidConstraint", "optionCoverageShortfall",
        ]
        cli_codes = ["unknownField", "DECODE_ERROR", "USAGE_ERROR", "IO_ERROR", "INTERNAL_ERROR"]
        for code in policy_rules + runtime_codes + validation_kinds + kernel_names + kernel_labels + issue_codes + trade_codes + cli_codes:
            check(code in listed, f"explain --list missing required code {code!r}")
        for code in policy_rules + runtime_codes:
            eproc = run_cli(["explain", code])
            check(eproc.returncode == 0 and bool(eproc.stdout.strip()), f"explain {code} must be accepted; got {eproc.returncode}: {eproc.stderr[:200]}")
        for code in listed:
            eproc = run_cli(["explain", code])
            check(eproc.returncode == 0 and bool(eproc.stdout.strip()), f"explain --list code {code!r} not accepted by explain; got {eproc.returncode}: {eproc.stderr[:200]}")
        proc = run_cli(["show-policy", "--strict"])
        check(proc.returncode == 0, "show-policy failed")
        if proc.returncode == 0:
            errs = validate(json.loads(proc.stdout), SCHEMAS["policy-profile.schema.json"])
            check(not errs, f"show-policy schema errors={errs[:8]}")

        # ---- Wave 5B-1: --verified, sign-evidence, emit, conformance, refinement, migration ----
        def _deep(obj):
            return json.loads(json.dumps(obj))

        def _write(name, obj):
            p = Path(td) / name
            p.write_text(json.dumps(obj, indent=2) + "\n")
            return p

        new_codes = [
            "transitiveFlowViolation", "protocolViolation", "unverifiedAttestation",
            "undeclaredComponent", "undeclaredModuleDependency", "undeclaredStoreWrite",
            "undeclaredStoreRead", "undeclaredPort", "contractVersionDrift",
            "breakingPortRemoval", "breakingContractChange", "unmigratedStoreOwnerChange",
            "writeSovereigntyBroken",
        ]
        for code in new_codes:
            check(code in listed, f"explain --list missing Wave 5B-1 code {code!r}")
            eproc = run_cli(["explain", code])
            check(eproc.returncode == 0 and bool(eproc.stdout.strip()),
                  f"explain {code} must be accepted; got {eproc.returncode}: {eproc.stderr[:200]}")
        proc = run_cli(["show-policy", "--verified"])
        check(proc.returncode == 0, "show-policy --verified failed")
        if proc.returncode == 0:
            pol = json.loads(proc.stdout)
            check(pol.get("requireInformationFlow") is True and pol.get("requireProtocolSafety") is True
                  and pol.get("requireCryptographicAttestation") is True,
                  "show-policy --verified must enable IFC, protocol safety, and attestation")

        secret = "test-secret-key"
        vbase = json.loads((EXAMPLES / "verified_architecture.json").read_text())
        vbase["attesters"] = [{"id": "ci-checkout", "publicKey": secret, "algorithm": "hmac-sha256"}]
        vbase["declassifiers"] = [{
            "connector": "web-to-orders", "maxSourceClassification": "confidentialData",
            "targetClassification": "publicData", "approver": "team-compliance", "expiresAt": 200,
        }]
        vbase["connectorProtocols"] = [{
            "connector": "web-to-orders", "delivery": "atMostOnce", "idempotent": True, "ordered": True,
        }]
        check(not validate(vbase, SCHEMAS["architecture.schema.json"]),
              "verified-profile fixture (attesters/declassifiers/connectorProtocols) must be schema-valid")
        unsigned_path = _write("unsigned_verified.json", vbase)
        signed_path = Path(td) / "signed_verified.json"
        proc = run_cli(["sign-evidence", str(unsigned_path), "--key", secret, "--output", str(signed_path)])
        check(proc.returncode == 0, f"sign-evidence failed: {proc.returncode} {proc.stderr[:200]} {proc.stdout[:200]}")
        check(signed_path.exists(), "sign-evidence did not create --output file")
        signed = json.loads(signed_path.read_text()) if signed_path.exists() else {}
        check(not validate(signed, SCHEMAS["architecture.schema.json"]),
              "signed architecture must be schema-valid")
        check(bool(signed.get("assessments")) and str(signed["assessments"][0].get("signature", "")).startswith("hmac-sha256:"),
              "sign-evidence must set an hmac-sha256: signature on every assessment")
        check(signed.get("assessments", [{}])[0].get("signature") != "demo-attestation-not-verified",
              "sign-evidence must replace the placeholder signature")
        proc = run_cli(["validate-architecture", str(signed_path), "--verified", "--as-of", "100"])
        check(proc.returncode == 0, f"--verified must accept signed fixture; got {proc.returncode}: {proc.stdout[:300]}")
        if proc.returncode == 0:
            rep = json.loads(proc.stdout)
            check(rep.get("accepted") is True and rep.get("profileName") == "verified",
                  "--verified report must be accepted with profileName=verified")
        # sha256-envelope signing also verifies when attester declares that algorithm.
        env_base = _deep(vbase)
        env_base["attesters"] = [{"id": "ci-checkout", "publicKey": secret, "algorithm": "sha256-envelope"}]
        env_unsigned = _write("unsigned_envelope.json", env_base)
        env_signed = Path(td) / "signed_envelope.json"
        proc = run_cli(["sign-evidence", str(env_unsigned), "--key", secret,
                       "--algorithm", "sha256-envelope", "--output", str(env_signed)])
        check(proc.returncode == 0, f"sign-evidence sha256-envelope failed: {proc.returncode} {proc.stderr[:200]}")
        if env_signed.exists():
            env_data = json.loads(env_signed.read_text())
            check(str(env_data.get("assessments", [{}])[0].get("signature", "")).startswith("sha256:"),
                  "sha256-envelope signature must use sha256: prefix")
            proc = run_cli(["validate-architecture", str(env_signed), "--verified", "--as-of", "100"])
            check(proc.returncode == 0, f"--verified must accept sha256-envelope signed fixture; got {proc.returncode}")

        def _verified_reject(mutator, needle, label):
            data = _deep(signed)
            mutator(data)
            p = _write(f"verified_reject_{label}.json", data)
            proc2 = run_cli(["validate-architecture", str(p), "--verified", "--as-of", "100"])
            check(proc2.returncode == 1, f"--verified must reject {label}; got {proc2.returncode}: {proc2.stdout[:300]}")
            if proc2.returncode == 1:
                check(needle in proc2.stdout, f"--verified rejection for {label} must mention {needle}: {proc2.stdout[:400]}")

        _verified_reject(lambda d: d["assessments"][0].update(signature="hmac-sha256:" + "0" * 64),
                         "unverifiedAttestation", "tampered-signature")
        _verified_reject(lambda d: d.update(declassifiers=[]),
                         "transitiveFlowViolation", "removed-declassifier")
        def _nonidem(d):
            d["connectors"][0]["mode"] = "async"
            d["connectorProtocols"] = [{"connector": "web-to-orders", "delivery": "atLeastOnce",
                                        "idempotent": False, "ordered": False}]
        _verified_reject(_nonidem, "nonIdempotentAtLeastOnce", "nonidempotent-async")
        def _deadlock(d):
            d["ports"] += [{"id": "orders.web.req", "owner": "orders", "direction": "required"},
                           {"id": "web.api.prov", "owner": "web", "direction": "provided"}]
            d["connectors"] += [{"id": "orders-to-web", "client": "orders.web.req",
                                 "server": "web.api.prov", "mode": "sync"}]
            d["portContracts"] += [{"port": "orders.web.req", "name": "orders-api", "major": 1, "minor": 1},
                                   {"port": "web.api.prov", "name": "orders-api", "major": 1, "minor": 2}]
            d["zoneGateways"] += [{"connector": "orders-to-web", "approved": True,
                                   "approver": "team-compliance", "expiresAt": 200}]
        _verified_reject(_deadlock, "syncDeadlockCycle", "sync-deadlock")

        # emit: refuses unverified/invalid, succeeds on strict-passing verified_architecture.json.
        emit_out = Path(td) / "emit-out"
        proc = run_cli(["emit", "examples/invalid_architecture.json", "--as-of", "100", "--strict",
                        "--target", "all", "--out-dir", str(emit_out)])
        check(proc.returncode == 1, f"emit must refuse invalid architecture; got {proc.returncode}: {proc.stdout[:300]}")
        try:
            erep = json.loads(proc.stdout)
            check(erep.get("emitted") is False and erep.get("accepted") is False,
                  "emit refusal must report emitted=false, accepted=false")
        except Exception as exc:
            ERRORS.append(f"emit refusal stdout not JSON: {exc}; {proc.stdout[:200]}")
        proc = run_cli(["emit", "examples/verified_architecture.json", "--as-of", "100", "--strict",
                        "--target", "all", "--out-dir", str(emit_out)])
        check(proc.returncode == 0, f"emit must succeed on verified_architecture.json; got {proc.returncode}: {proc.stdout[:300]} {proc.stderr[:200]}")
        if proc.returncode == 0:
            erep = json.loads(proc.stdout)
            check(erep.get("emitted") is True and erep.get("accepted") is True and erep.get("command") == "emit",
                  "emit success envelope must report emitted/accepted/command")
            check(erep.get("target") == "all" and erep.get("outDir") == str(emit_out),
                  "emit success envelope must echo target and outDir")
            arts = erep.get("artifacts", [])
            check(erep.get("artifactCount") == len(arts) and len(arts) >= 5,
                  "emit artifactCount must match artifacts list")
            paths = {a.get("path") for a in arts}
            for req in ["k8s/network-policies.yaml", "k8s/deployments.yaml", "sql/store-sovereignty.sql",
                        "rust/Cargo.toml", "tests/fitness-harness.json"]:
                check(req in paths, f"emit --target all missing artifact {req}")
                check((emit_out / req).exists(), f"emit did not write {req} under out-dir")
            for art in arts:
                fpath = emit_out / art.get("path", "")
                if fpath.exists():
                    check(hashlib.sha256(fpath.read_bytes()).hexdigest() == art.get("sha256"),
                          f"emit sha256 mismatch for {art.get('path')}")

        # check-conformance: clean identical extraction passes; rogue facts fail.
        proc = run_cli(["check-conformance", "examples/verified_architecture.json", "examples/verified_architecture.json"])
        check(proc.returncode == 0, f"check-conformance clean must pass; got {proc.returncode}: {proc.stdout[:300]}")
        if proc.returncode == 0:
            crep = json.loads(proc.stdout)
            check(crep.get("accepted") is True and crep.get("conforms") is True and crep.get("issues") == [],
                  "check-conformance clean envelope mismatch")
            check(crep.get("specComponents") == 2 and crep.get("extractedComponents") == 2,
                  "check-conformance component counts mismatch")
        proc = run_cli(["check-conformance", "examples/verified_architecture.json",
                        "examples/verified_architecture.json", "--format", "pretty"])
        check(proc.returncode == 0 and "conforms" in proc.stdout,
              "check-conformance pretty must render a conforming summary")
        rogue = _deep(vbase)
        rogue["components"] = rogue.get("components", []) + ["rogue"]
        rogue["writes"] = rogue.get("writes", []) + [{"writer": "web", "store": "orders.db"}]
        rogue["moduleDependencies"] = rogue.get("moduleDependencies", []) + [{"source": "web-mod", "target": "billing"}]
        rogue_path = _write("rogue_extracted.json", rogue)
        proc = run_cli(["check-conformance", "examples/verified_architecture.json", str(rogue_path)])
        check(proc.returncode == 1, f"check-conformance rogue extraction must fail; got {proc.returncode}")
        if proc.returncode == 1:
            crep = json.loads(proc.stdout)
            check(crep.get("conforms") is False and crep.get("accepted") is False,
                  "check-conformance rogue envelope must report conforms=false")
            check("undeclaredStoreWrite" in proc.stdout, "check-conformance must report undeclaredStoreWrite")
            check("undeclaredModuleDependency" in proc.stdout, "check-conformance must report undeclaredModuleDependency")

        # check-refinement: valid orders decomposition passes; broken sovereignty fails.
        concrete = _deep(vbase)
        concrete["components"] = ["web", "orders-api", "orders-worker"]
        concrete["componentOwners"] = [{"subject": "web", "owner": "team-web"},
                                       {"subject": "orders-api", "owner": "team-orders"},
                                       {"subject": "orders-worker", "owner": "team-orders"}]
        concrete["ports"] = [{"id": "web.orders.req", "owner": "web", "direction": "required"},
                             {"id": "orders.api.prov", "owner": "orders-api", "direction": "provided"}]
        concrete["writes"] = [{"writer": "orders-api", "store": "orders.db"}]
        concrete["reads"] = [{"reader": "orders-api", "store": "orders.db"}]
        concrete["placements"] = [{"component": "web", "unit": "prod-cluster"},
                                  {"component": "orders-api", "unit": "prod-cluster"},
                                  {"component": "orders-worker", "unit": "prod-cluster"}]
        concrete_path = _write("concrete_refined.json", concrete)
        rmap = {
            "componentMap": [{"concrete": "web", "abstract": "web"},
                             {"concrete": "orders-api", "abstract": "orders"},
                             {"concrete": "orders-worker", "abstract": "orders"}],
            "storeMap": [{"concrete": "orders.db", "abstract": "orders.db"}],
            "unitMap": [{"concrete": "prod-cluster", "abstract": "prod-cluster"}],
        }
        map_path = _write("refinement_map.json", rmap)
        proc = run_cli(["check-refinement", str(concrete_path), "examples/verified_architecture.json", str(map_path)])
        check(proc.returncode == 0, f"check-refinement valid decomposition must pass; got {proc.returncode}: {proc.stdout[:300]} {proc.stderr[:200]}")
        if proc.returncode == 0:
            rrep = json.loads(proc.stdout)
            check(rrep.get("accepted") is True and rrep.get("refines") is True and rrep.get("issues") == [],
                  "check-refinement valid envelope mismatch")
        broken_map = _deep(rmap)
        broken_map["componentMap"][1]["abstract"] = "web"
        broken_map_path = _write("refinement_map_broken.json", broken_map)
        proc = run_cli(["check-refinement", str(concrete_path), "examples/verified_architecture.json", str(broken_map_path)])
        check(proc.returncode == 1, f"check-refinement broken sovereignty must fail; got {proc.returncode}")
        if proc.returncode == 1:
            check("writeSovereigntyBroken" in proc.stdout,
                  "check-refinement broken case must report writeSovereigntyBroken")

        # check-migration: safe minor bump passes; breaking major bump fails.
        mig_a = _deep(vbase)
        mig_b = _deep(vbase)
        for c in mig_b.get("portContracts", []):
            if c.get("port") == "orders.api.prov":
                c["minor"] = 3
        mig_c = _deep(vbase)
        for c in mig_c.get("portContracts", []):
            if c.get("port") == "orders.api.prov":
                c["major"] = 2
                c["minor"] = 0
        mig_a_path = _write("migration_a.json", mig_a)
        mig_b_path = _write("migration_b_minor.json", mig_b)
        mig_c_path = _write("migration_c_major.json", mig_c)
        proc = run_cli(["check-migration", str(mig_a_path), str(mig_b_path)])
        check(proc.returncode == 0, f"check-migration safe minor bump must pass; got {proc.returncode}: {proc.stdout[:300]} {proc.stderr[:200]}")
        if proc.returncode == 0:
            mrep = json.loads(proc.stdout)
            check(mrep.get("accepted") is True and mrep.get("safe") is True and mrep.get("stepCount") == 1
                  and mrep.get("stepIssues") == [], "check-migration safe envelope mismatch")
        proc = run_cli(["check-migration", str(mig_a_path), str(mig_c_path)])
        check(proc.returncode == 1, f"check-migration breaking major bump must fail; got {proc.returncode}")
        if proc.returncode == 1:
            mrep = json.loads(proc.stdout)
            check(mrep.get("safe") is False and mrep.get("accepted") is False,
                  "check-migration breaking envelope must report safe=false")
            check("breakingContractChange" in proc.stdout,
                  "check-migration breaking case must report breakingContractChange")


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
