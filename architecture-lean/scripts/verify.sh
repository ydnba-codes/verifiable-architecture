#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

echo "== Forbidden proof shortcuts (comment/string-aware scanner) =="
python3 scripts/check_forbidden.py --self-test
python3 scripts/check_forbidden.py .

echo "== Extension invariants =="
python3 scripts/check_extension.py .

echo "== Documentation links =="
python3 scripts/check_doc_links.py

echo "== Build =="
if ! build_output="$(lake build 2>&1)"; then
  printf '%s\n' "$build_output"
  exit 1
fi
printf '%s\n' "$build_output"
if printf '%s\n' "$build_output" | grep -Eq "declaration uses .sorry."; then
  echo "error: build emitted a declaration-uses-sorry warning" >&2
  exit 1
fi

echo "== Axiom audit =="
if ! audit_output="$(lake env lean scripts/AxiomAudit.lean 2>&1)"; then
  printf '%s\n' "$audit_output"
  exit 1
fi
printf '%s\n' "$audit_output"
python3 - "$audit_output" <<'PY'
import re, sys
text = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
bad = []
for block in re.findall(r"depends on axioms:\s*\[(.*?)\]", text, re.S):
    names = {name.strip() for name in block.split(",") if name.strip()}
    extra = names - allowed
    if extra:
        bad.append(sorted(extra))
if bad:
    print(f"error: non-standard axioms in audit: {bad}", file=sys.stderr)
    sys.exit(1)
count = len(re.findall(r"(?:depends on axioms:|does not depend on any axioms)", text))
if count == 0:
    print("error: axiom audit produced no results", file=sys.stderr)
    sys.exit(1)
print(f"axiom audit guard: {count} declarations use only standard Lean axioms or none")
PY

echo "== Executable demo =="
lake exe architecture-demo > /dev/null
echo "demo ran successfully"

echo "== CLI JSON fixtures =="
CLI_JSON="$(mktemp)"
trap 'rm -f "$CLI_JSON"' EXIT

lake exe architecture-check validate-architecture examples/verified_architecture.json --strict > "$CLI_JSON"
python3 - "$CLI_JSON" <<'PY'
import json, sys
d = json.load(open(sys.argv[1], encoding="utf-8"))
assert d["accepted"] is True
assert d["architectureValid"] is True
assert d["archOk"] is True
assert d["policyViolations"] == []
assert d["profile"]["requireSecurityPolicy"] is True
PY

set +e
lake exe architecture-check validate-architecture examples/invalid_architecture.json > "$CLI_JSON"
code=$?
set -e
if [ "$code" -ne 1 ]; then echo "expected exit 1 for invalid architecture, got $code" >&2; exit 1; fi
python3 - "$CLI_JSON" <<'PY'
import json, sys
d = json.load(open(sys.argv[1], encoding="utf-8"))
assert d["accepted"] is False
assert d["architectureValid"] is False
assert any("axiomViolation" in issue for issue in d["diagnosticIssues"])
PY

lake exe architecture-check validate-architecture examples/minimal_architecture.json --minimal > "$CLI_JSON"
python3 - "$CLI_JSON" <<'PY'
import json, sys
d = json.load(open(sys.argv[1], encoding="utf-8"))
assert d["accepted"] is True
assert d["profile"]["requireConnectorContracts"] is False
PY

lake exe architecture-check validate-trade examples/minimal_trade_study.json > "$CLI_JSON"
python3 - "$CLI_JSON" <<'PY'
import json, sys
d = json.load(open(sys.argv[1], encoding="utf-8"))
assert d["accepted"] is True
assert d["problems"] == []
assert d["report"]["chosen"] == "a"
PY

lake exe architecture-check validate-trade examples/verified_trade_study.json --strict > "$CLI_JSON"
python3 - "$CLI_JSON" <<'PY'
import json, sys
d = json.load(open(sys.argv[1], encoding="utf-8"))
assert d["accepted"] is True
assert d["problems"] == []
assert d["profile"]["requireOptionVariants"] is True
PY

set +e
lake exe architecture-check validate-trade examples/duplicate_option_trade_study.json > "$CLI_JSON"
code=$?
set -e
if [ "$code" -ne 1 ]; then echo "expected exit 1 for duplicate options, got $code" >&2; exit 1; fi
python3 - "$CLI_JSON" <<'PY'
import json, sys
d = json.load(open(sys.argv[1], encoding="utf-8"))
assert d["accepted"] is False
assert any("duplicateOption" in p for p in d["problems"])
PY

set +e
lake exe architecture-check validate-architecture examples/malformed.json > "$CLI_JSON"
code=$?
set -e
if [ "$code" -ne 2 ]; then echo "expected exit 2 for malformed JSON, got $code" >&2; exit 1; fi
python3 - "$CLI_JSON" <<'PY'
import json, sys
d = json.load(open(sys.argv[1], encoding="utf-8"))
assert d["accepted"] is False
assert "error" in d
PY

lake exe architecture-check reconcile-architecture examples/verified_architecture.json examples/runtime_observations.json > "$CLI_JSON"
python3 - "$CLI_JSON" <<'PY'
import json, sys
d = json.load(open(sys.argv[1], encoding="utf-8"))
assert d["clean"] is True
assert d["architectureValid"] is True
assert d["issues"] == []
PY

set +e
lake exe architecture-check reconcile-architecture examples/verified_architecture.json examples/runtime_observations_drifted.json > "$CLI_JSON"
code=$?
set -e
if [ "$code" -ne 1 ]; then echo "expected exit 1 for runtime drift, got $code" >&2; exit 1; fi
python3 - "$CLI_JSON" <<'PY'
import json, sys
d = json.load(open(sys.argv[1], encoding="utf-8"))
assert d["clean"] is False
assert len(d["issues"]) >= 2
PY

check_parse_error() {
  local label="$1"; shift
  set +e
  lake exe architecture-check "$@" > "$CLI_JSON"
  local code=$?
  set -e
  if [ "$code" -ne 2 ]; then
    echo "expected exit 2 for $label, got $code" >&2
    exit 1
  fi
  python3 - "$CLI_JSON" <<'PY'
import json, sys
d = json.load(open(sys.argv[1], encoding="utf-8"))
assert d["accepted"] is False
assert "error" in d
PY
}

check_parse_error "missing assessment required fields" validate-architecture examples/schema_invalid_assessment.json --minimal
check_parse_error "missing trade architecture" validate-trade examples/schema_invalid_trade_study.json --minimal
check_parse_error "missing variant architecture" validate-trade examples/schema_invalid_variant.json --minimal
check_parse_error "unreadable architecture file" validate-architecture examples/does-not-exist.json --minimal
check_parse_error "unreadable observation file" reconcile-architecture examples/verified_architecture.json examples/does-not-exist-observations.json

echo "CLI fixtures passed"
