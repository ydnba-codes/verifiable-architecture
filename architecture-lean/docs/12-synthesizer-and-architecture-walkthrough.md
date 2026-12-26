# CEGIS Constraint Synthesis, Repo Architecture & Walkthrough

Writing a 300-line strict `architecture.json` by hand—balancing replica counts across failure domains, anti-affinity separations, and cross-zone gateways—is tedious and error-prone. `tools/synthesizer/synthesize.py` flips that around: you state the constraints, a backtracking solver synthesizes a valid layout (or explains why your requirements are unsatisfiable), and a CEGIS loop verifies it directly against `architecture-check`.

---

## 1. Constraint Satisfaction & CEGIS Loop

### The Placement CSP

Given components $C$, deployment units $U$, and failure-domain map $\mathrm{dom} : U \to D$:

- **Variable per component $c \in C$:** a subset of units $X_c \subseteq U$.
- **Domain constraint:** $|X_c| = \max(1, r_c)$ and $|\{\mathrm{dom}(u) \mid u \in X_c\}| \ge r_c$, where $r_c = \text{minReplicas}(c)$.
- **Pairwise separation constraints:**
  - `differentUnits`: $X_a \cap X_b = \varnothing$
  - `differentDomains`: $X_a \cap X_b = \varnothing \;\land\; \mathrm{dom}(X_a) \cap \mathrm{dom}(X_b) = \varnothing$
- **Trust monotonicity:** for any cross-zone connector $c \to s$, $\tau(\text{zone}(c)) \le \tau(\text{zone}(s))$.

If no assignment exists (for instance, `minReplicas: 3` with only 2 failure domains, or a high-trust → low-trust connector), the solver stops immediately with a structured UNSAT diagnosis (`insufficient-failure-domains`, `separation-conflict`, `trust-downgrade`). When design options and weights are included, it also computes both the strict Pareto frontier and the weighted interval robust-dominance frontier.

### The CEGIS Verification Loop

```mermaid
flowchart TD
    Req["Compact Requirements JSON"] --> Norm["Normalize & Check Trust Monotonicity"]
    Norm -->|"trust downgrade"| Unsat["UNSAT Diagnosis (exit 1)"]
    Norm --> CSP["Backtracking Placement CSP Solver"]
    CSP -->|"no valid assignment"| Unsat
    CSP --> Build["Build Strict-Schema Architecture JSON\n(ports, contracts, gateways, lifecycle, evidence)"]
    Build --> Check["Run architecture-check --strict / --standard"]
    Check -->|"accepted = true (exit 0)"| Done["Verified Architecture JSON"]
    Check -->|"rejected (counterexamples)"| Repair["Parse Violations & Apply Deterministic Repairs\n(up to --max-iters)"]
    Repair --> Check
```

---

## 2. Complete Repository Architecture Map

```mermaid
flowchart TB
    subgraph Lean["architecture-lean/ (Pure Lean 4.37.1, 0 external deps)"]
        Kernel["Kernel/\nSyntax (47 fields), Axioms (10),\nWitness, Consistency, Independence"]
        Sem["Semantics/ (19 modules)\nEvidence, Diagnostics, Validation, Modules,\nContracts, Deployment, Security, Quantitative,\nGovernance, Runtime, Tradeoffs, Weighted,\nInformationFlow, Protocols, Refinement,\nConformance, Attestation, Policy"]
        Specs["Specs/ (17 modules)\nIndependent Prop specs +\nreflection & walk-completeness proofs"]
        Codegen["Codegen/Emit.lean\nK8s, SQL, TS, Rust, OpenAPI, Tests"]
        IO["IO/\nJson.lean (strict keys/defaults)\nSha256.lean (O(n) FIPS 180-4)"]
        CLI["CheckMain.lean → architecture-check"]

        Kernel --> Sem --> Specs
        Sem --> Codegen
        Sem --> IO
        Codegen --> CLI
        IO --> CLI
    end

    subgraph Tools["tools/ (Zero-Dep Python Stdlib)"]
        Ext["extractors/\nextract_code, extract_k8s,\nextract_openapi, extract_all"]
        Syn["synthesizer/\nsynthesize.py (CSP + CEGIS + Pareto)"]
    end

    subgraph Integrations["Delivery & Agent Harness"]
        Skill["skills/verifiable-architecture/SKILL.md"]
        Act["action.yml + dist/index.js"]
        Docker["Dockerfile (multi-arch, non-root)"]
        CI[".github/workflows/ ci.yml & release.yml"]
    end

    Syn <-->|"CEGIS oracle"| CLI
    Ext -->|"extracted.json & observations.json"| CLI
    CLI -->|"emit"| Ext
    Skill --> CLI
    Act --> CLI
```

### Verification Pipeline (`scripts/verify.sh` & Tests)

| Gate | Command | What It Guarantees |
|---|---|---|
| Forbidden shortcuts | `python3 scripts/check_forbidden.py .` | Zero `axiom`, `sorry`, `sorryAx`, `admit`, `native_decide`, `ofReduceBool` across 53 Lean files |
| Extension invariants | `python3 scripts/check_extension.py .` | All 47 `Architecture` fields defaulted & synced with schema; all 49 modules reachable; all 10 independence theorems present |
| Doc link check | `python3 scripts/check_doc_links.py` | 0 broken relative links across all Markdown docs |
| Lean build + demo | `lake build && lake exe architecture-demo` | All 637 theorems type-check; NIST SHA-256 & RFC 4231 HMAC-SHA256 vectors pass |
| Axiom audit | `lake env lean scripts/AxiomAudit.lean` | 132 audited declarations depend only on `{propext, Classical.choice, Quot.sound}` |
| Schema & CLI contract | `python3 scripts/check_schemas.py` | 510 assertions covering gates, `--verified`, SARIF, JUnit, waivers, baselines, `emit`, conformance, refinement, migration, >100 KB SHA-256 |
| Extractors & Synthesizer | `python3 tools/extractors/test_extractors.py` & `tools/synthesizer/test_synthesizer.py` | 11 end-to-end tests including live `--strict` CEGIS synthesis |
| GitHub Action & DCO | `node .github/scripts/test_action.cjs` & `.github/scripts/check_dco.py` | Hyphenated Action inputs, quote splitting, annotations, and `Signed-off-by` enforcement |

---

## 3. End-to-End Walkthrough

Every command below runs cleanly from the repository root once `architecture-check` is built (`cd architecture-lean && lake build architecture-check`).

```bash
export CLI="$PWD/architecture-lean/.lake/build/bin/architecture-check"
export WORK="$(mktemp -d)"
export AS_OF=100
```

### Step 1 — Write a Compact Requirements Spec & Synthesize with CEGIS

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

The solver places `orders` across two distinct AZs, places `web` in the third AZ (satisfying `differentDomains`), synthesizes the approved cross-zone gateway, and verifies the result with `architecture-check --strict`.

### Step 2 — Add IFC Declassifier, Protocol, Attester & Sign Evidence

```bash
python3 - "$WORK/synthesized.json" "$WORK/enriched.json" <<'PY'
import json, sys
arch = json.load(open(sys.argv[1]))
issuer = arch["assessments"][0]["issuer"]
arch["attesters"] = [{"id": issuer, "publicKey": "demo-hmac-secret", "algorithm": "hmac-sha256"}]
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

"$CLI" sign-evidence "$WORK/enriched.json" \
  --key "demo-hmac-secret" --output "$WORK/verified.json"
```

### Step 3 — Run the `--verified` Gate & Compile Artifacts (`emit`)

```bash
"$CLI" validate-architecture "$WORK/verified.json" \
  --as-of "$AS_OF" --verified --format pretty

"$CLI" emit "$WORK/verified.json" \
  --as-of "$AS_OF" --verified --target all --out-dir "$WORK/generated"
```

### Step 4 — Extract Back from Emitted Artifacts & Verify Conformance

```bash
python3 tools/extractors/extract_all.py \
  --repo "$WORK/generated/typescript" \
  --k8s "$WORK/generated/k8s" \
  --openapi "$WORK/generated/openapi" \
  --out "$WORK/extracted.json" \
  --as-of "$AS_OF"

"$CLI" check-conformance "$WORK/verified.json" "$WORK/extracted.json" --format pretty
```

Result: `conforms=true`, exit `0`.

### Step 5 — Verify a Zero-Downtime Contract Upgrade (`check-migration`)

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

Result: `safe=true`, exit `0`. Try bumping `major` instead of `minor` and watch `check-migration` immediately reject it with `breakingContractChange`.

---

**Related reading:** [09-mathematical-foundations.md](09-mathematical-foundations.md) · [10-information-flow-protocols-and-evolution.md](10-information-flow-protocols-and-evolution.md) · [11-cryptography-codegen-and-conformance.md](11-cryptography-codegen-and-conformance.md) · [06-json-cli-policy.md](06-json-cli-policy.md)
