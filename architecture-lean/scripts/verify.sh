#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
PYTHON="${PYTHON:-$(command -v python3 || command -v python)}"

echo "== Forbidden proof shortcuts (comment/string-aware scanner) =="
"$PYTHON" scripts/check_forbidden.py --self-test
"$PYTHON" scripts/check_forbidden.py .

echo "== Extension invariants =="
"$PYTHON" scripts/check_extension.py .

echo "== Documentation links =="
"$PYTHON" scripts/check_doc_links.py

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

echo "== Build CLI =="
lake build architecture-check

echo "== Axiom audit =="
if ! audit_output="$(lake env lean scripts/AxiomAudit.lean 2>&1)"; then
  printf '%s\n' "$audit_output"
  exit 1
fi
printf '%s\n' "$audit_output"
"$PYTHON" - "$audit_output" <<'PY'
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

echo "== JSON schemas, CLI contract, baselines, reconciliation =="
"$PYTHON" scripts/check_schemas.py

echo "== CLI smoke =="
CLI=./.lake/build/bin/architecture-check
if [ ! -x "$CLI" ] && [ -x "${CLI}.exe" ]; then CLI="${CLI}.exe"; fi
test -x "$CLI"
TMP_INIT="$(mktemp)"
trap 'rm -f "$TMP_INIT"' EXIT
"$CLI" --version | grep -q "1.0.0"
"$CLI" --help | grep -q "validate-architecture"
"$CLI" validate-architecture examples/verified_architecture.json --strict --as-of 100 > /dev/null
"$CLI" validate-architecture examples/verified_architecture.json --strict --as-of 100 --format pretty > /dev/null
"$CLI" validate-trade examples/verified_trade_study.json --strict --as-of 100 > /dev/null
"$CLI" reconcile-architecture examples/verified_architecture.json examples/runtime_observations.json --strict --as-of 100 > /dev/null
"$CLI" init --output "$TMP_INIT" > /dev/null
echo "CLI smoke passed"

echo "All verification checks passed."
