# 1. Getting Started & CLI Guide

Everything you need to install `architecture-check`, run your first verified gate, and walk through the full synthesize → verify → emit → extract → conformance loop in five minutes.

---

## Install

**Option A — Prebuilt binary** (Linux x86_64, macOS arm64/x86_64, Windows x86_64):

```bash
curl -fsSL https://github.com/ydnba-codes/verifiable-architecture/releases/download/v1.0.0/architecture-check-linux-x86_64 \
  -o architecture-check && chmod +x architecture-check
./architecture-check --version
```

**Option B — Build from source** (Lean 4.37.1 via `elan`):

```bash
cd architecture-lean
export PATH="$HOME/.elan/bin:$PATH"
lake build architecture-check
./scripts/verify.sh
```

---

## Command Reference

Every gate command requires `--as-of UNIX`. The CLI overwrites any `asOf` inside the JSON file with that value so a submitted model cannot extend its own evidence expiry. Pass `-` as a path to read stdin.

| Command | What It Does |
|---|---|
| `init [--output FILE]` | Writes a minimal valid starter `architecture.json` (passes `--standard --as-of 10`). |
| `validate-architecture FILE --as-of T` | Runs kernel axioms, structural validation, goal alignment, and the chosen policy profile. |
| `validate-trade FILE --as-of T` | Validates a trade study, checks option variants, and computes Pareto + weighted frontiers. |
| `reconcile-architecture FILE OBS --as-of T` | Compares live `RuntimeObservation` telemetry against declared placements, digests, and environments. |
| `emit FILE --as-of T --out-dir DIR --target TGT` | Gate-enforced compiler: refuses invalid models; compiles accepted models into `k8s`, `sql`, `typescript`, `rust`, `openapi`, `tests`, or `all`. |
| `check-conformance SPEC EXTRACTED` | Verifies extracted code/IaC facts don't violate or drift from the architecture spec. |
| `check-refinement CONC ABS MAP` | Checks that a concrete decomposition preserves abstract ownership and placement rules. |
| `check-migration V1 V2 [V3 ...]` | Verifies every consecutive rollout step is expand-and-contract zero-downtime safe. |
| `sign-evidence FILE --key SECRET` | Cryptographically signs every assessment using pure Lean `hmac-sha256` or `sha256-envelope`. |
| `show-policy [--minimal\|--standard\|--strict\|--verified]` | Prints the resolved `PolicyProfile` JSON. |
| `explain CODE \| --list` | Prints remediation advice for any violation/error code (`--list` shows all supported codes). |

### Exit Codes & Output Formats

```mermaid
flowchart LR
    Run["architecture-check ..."]
    Run --> E0["0: Accepted / Clean"]
    Run --> E1["1: Rejected / Drift"]
    Run --> E2["2: Usage Error"]
    Run --> E3["3: File I/O Error"]
    Run --> E4["4: JSON / Unknown Key / Decode Error"]
```

- `--format json` *(default)* — deterministic JSON envelope carrying `schemaVersion`, `toolVersion`, `inputSha256`, `modelSha256`, `policySha256`, `profileName`, `asOf`, `accepted`, and `rawAccepted`. Errors always go to **stderr** as JSON so stdout stays safe to pipe.
- `--format pretty` — compact human summary grouped by validation, policy, and diagnostic findings.
- `--format sarif` *(for `validate-architecture`)* — SARIF 2.1.0 for GitHub Code Scanning with per-finding rule IDs (`policy/unauthorizedCrossZone`, `validation/kernelAxiom`, etc.), `partialFingerprints`, `"warning"` level for advisory `crossOwnerRead`, kernel deduplication, and automatic baseline filtering.
- `--format junit` — JUnit XML for CI dashboards.

### Strict JSON Parsing

All JSON schemas under `schema/` are closed (`additionalProperties: false`). Before default merging, the parser rejects unknown keys at any nesting depth and reports the exact JSON Pointer:

```json
{"code": "DECODE_ERROR", "message": "unknown field at $.assessments[0].expires_at"}
```

That stops a typo like `expires_at` from silently disabling an expiry check. Optional top-level fields and optional nested fields (`Assessment`, `LifecycleRecord`, `Waiver`, `ZoneGateway`, `ComponentArtifact`, `ConnectorProtocol`) are filled from defaults; required array-element fields are never synthesized. Use `--allow-unknown-fields` only when interoperating with forward-compatible tooling.

---

## 5-Minute End-to-End Walkthrough

Run this from the repository root after building `architecture-check`:

```bash
export CLI="$PWD/architecture-lean/.lake/build/bin/architecture-check"
export WORK="$(mktemp -d)"
export AS_OF=100
```

### 1. Synthesize a strict-valid architecture from requirements

```bash
cat > "$WORK/reqs.json" <<'EOF'
{
  "asOf": 100,
  "modelVersion": 1,
  "approver": "team-sec",
  "principals": [
    {"id": "team-web", "kind": "team"},
    {"id": "team-orders", "kind": "team"},
    {"id": "team-sec", "kind": "team"}
  ],
  "trustZones": [
    {"id": "edge", "trustLevel": 0},
    {"id": "core", "trustLevel": 2}
  ],
  "environments": [{"id": "prod", "kind": "production"}],
  "failureDomains": [
    {"id": "az-a", "kind": "zone"},
    {"id": "az-b", "kind": "zone"},
    {"id": "az-c", "kind": "zone"}
  ],
  "deploymentUnits": [
    {"id": "prod-a", "environment": "prod", "domain": "az-a"},
    {"id": "prod-b", "environment": "prod", "domain": "az-b"},
    {"id": "prod-c", "environment": "prod", "domain": "az-c"}
  ],
  "components": [
    {"id": "web", "owner": "team-web", "zone": "edge", "clearance": "publicData", "minReplicas": 1, "layer": "application", "digest": "sha256:web-v1"},
    {"id": "orders", "owner": "team-orders", "zone": "core", "clearance": "confidentialData", "minReplicas": 2, "layer": "domain", "digest": "sha256:orders-v1"}
  ],
  "stores": [
    {"id": "orders.db", "owner": "orders", "classification": "confidentialData", "readers": ["orders"]}
  ],
  "connectors": [
    {"id": "web-to-orders", "clientComponent": "web", "serverComponent": "orders", "mode": "sync", "contractName": "orders-api", "contractMajor": 1, "contractMinor": 2}
  ],
  "separationRequirements": [
    {"first": "web", "second": "orders", "kind": "differentDomains"}
  ],
  "goals": [
    {"id": "g-latency", "priority": "critical", "owner": "team-orders", "scenario": "s-p99", "threshold": {"unit": "ms", "op": "atMost", "target": 150}, "observed": 95}
  ],
  "decisions": [
    {"id": "d-split", "owner": "team-orders", "rationale": "Isolate edge from core across AZs.", "target": "orders", "targetKind": "component"}
  ]
}
EOF

python3 tools/synthesizer/synthesize.py \
  --requirements "$WORK/reqs.json" \
  --out "$WORK/synthesized.json" \
  --verify-with "$CLI" --profile strict
```

The solver places `orders` across two distinct AZs, puts `web` in the third AZ (`differentDomains`), generates the approved cross-zone gateway, and verifies the model against `architecture-check --strict`.

### 2. Add declassifier, protocol, attester & sign evidence

```bash
python3 - "$WORK/synthesized.json" "$WORK/enriched.json" <<'PY'
import json, sys
arch = json.load(open(sys.argv[1]))
issuer = arch["assessments"][0]["issuer"]
arch["attesters"] = [{"id": issuer, "publicKey": "demo-secret", "algorithm": "hmac-sha256"}]
arch["declassifiers"] = [{
    "connector": "web-to-orders",
    "maxSourceClassification": "confidentialData",
    "targetClassification": "publicData",
    "approver": "team-sec",
    "expiresAt": 200
}]
arch["connectorProtocols"] = [{
    "connector": "web-to-orders",
    "delivery": "atLeastOnce",
    "idempotent": True,
    "ordered": True,
    "compensatingConnector": None
}]
json.dump(arch, open(sys.argv[2], "w"), indent=2)
PY

"$CLI" sign-evidence "$WORK/enriched.json" --key "demo-secret" --output "$WORK/verified.json"
```

### 3. Pass `--verified` and compile infrastructure + code boundaries

```bash
"$CLI" validate-architecture "$WORK/verified.json" --as-of "$AS_OF" --verified --format pretty
"$CLI" emit "$WORK/verified.json" --as-of "$AS_OF" --verified --target all --out-dir "$WORK/generated"
```

### 4. Extract facts back out and prove conformance

```bash
python3 tools/extractors/extract_all.py \
  --repo "$WORK/generated/typescript" \
  --k8s "$WORK/generated/k8s" \
  --openapi "$WORK/generated/openapi" \
  --out "$WORK/extracted.json" --as-of "$AS_OF"

"$CLI" check-conformance "$WORK/verified.json" "$WORK/extracted.json" --format pretty
```

### 5. Prove a zero-downtime contract upgrade

```bash
python3 - "$WORK/verified.json" "$WORK/verified-v2.json" <<'PY'
import json, sys
arch = json.load(open(sys.argv[1]))
for c in arch["portContracts"]:
    if c["port"].endswith(".prov"):
        c["minor"] += 1
json.dump(arch, open(sys.argv[2], "w"), indent=2)
PY

"$CLI" check-migration "$WORK/verified.json" "$WORK/verified-v2.json" --format pretty
```

Try incrementing `major` instead of `minor` and `check-migration` immediately rejects the step with `breakingContractChange`.

---

**Next:** [2. The Model & Kernel Math](02-the-model-and-math.md)
