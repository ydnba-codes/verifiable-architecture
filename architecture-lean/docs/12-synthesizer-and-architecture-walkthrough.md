# 12 — CEGIS Constraint Synthesis, Repository Architecture & End-to-End Walkthrough

This chapter connects the formal core to the practical workflow:

1. **Constraint satisfaction and CEGIS synthesis** — how
   `tools/synthesizer/synthesize.py` turns a compact requirements JSON into a
   complete, strict-schema `Architecture`, solves placement as a backtracking
   CSP, synthesizes trust-zone gateways, ranks design options with Pareto and
   robust interval dominance, and repairs counterexamples in a CEGIS loop
   against `architecture-check`.
2. **Repository architecture map** — how the Lean kernel, semantics, specs,
   code generator, I/O, CLI, extractors, synthesizer, CI, action wrapper, and
   skill fit together, plus the complete verification pipeline.
3. **End-to-end walkthrough** — a copy-pasteable run from requirements JSON
   through synthesis, signing, `--verified` validation, `emit`, extraction,
   conformance, migration safety, and runtime reconciliation.

The cryptography, code-generation, and conformance details are in
[11-cryptography-codegen-and-conformance.md](11-cryptography-codegen-and-conformance.md);
the mathematical foundations are in
[09-mathematical-foundations.md](09-mathematical-foundations.md); the CLI
contract is in [06-json-cli-policy.md](06-json-cli-policy.md).

---

## 1. Constraint Satisfaction & CEGIS Synthesizer

`tools/synthesizer/synthesize.py` is pure Python using only the standard
library. It has two public entry points:

* `synthesize(requirements) -> dict` — normalize, solve placements, synthesize
  connectivity, build a complete `Architecture` dictionary;
* `cegis_synthesize(requirements, checker_bin, profile="strict",
  max_iters=5)` / `cegis_verify(...)` — run the verification/repair loop.

The CLI is:

```text
python3 tools/synthesizer/synthesize.py \
  --requirements reqs.json --out architecture.json \
  [--verify-with PATH_TO_architecture-check] [--profile strict|standard|minimal] \
  [--max-iters 5] [--report-out report.json] [--as-of UNIX]
```

Exit codes: `0` success (and accepted when `--verify-with` is used), `1`
UNSAT or verification not accepted, `2` invalid requirements, `3` read error,
`4` JSON parse error.

### 1.1 Requirements normalization

`_normalize_requirements` validates and fills defaults before solving:

* `asOf` (default `0`), `modelVersion` (default `1`), `approver` (default:
  first principal, else first component owner);
* `components` — each has `id`, `owner` (default `<id>-team`), `zone`
  (default first trust zone or `default-zone`), `clearance` (default
  `publicData`), `minReplicas` (default `1`), `module` (default
  `<id>-module`), `layer` (default `application`), `artifactVersion`
  (default `modelVersion`), optional `digest`;
* `trustZones` — `{id, trustLevel}`; missing zones referenced by components
  are auto-declared at trust level `0`;
* `stores` — `{id, owner, classification, readers}`; owner and readers must
  be declared components;
* `connectors` — `{id, clientComponent, serverComponent, mode
  sync|async, contractName, contractMajor, contractMinor}`;
* `environments`, `failureDomains`, `deploymentUnits` — units reference an
  environment and failure domain; missing referenced environments/domains are
  auto-declared;
* `separationRequirements` — `{first, second, kind}` with `kind ∈
  {differentUnits, differentDomains}`;
* `goals` — `{id, priority, owner, scenario, threshold {unit, op, target},
  observed, observedUnit}`; if no goals are supplied, a default
  `g-synthesized`/`s-synthesized` goal is created;
* `decisions` — `{id, owner, rationale, target, targetKind}`;
* optional `options`, `goalWeights`, `weightedOptions`, and `layers` (rank
  overrides) for trade analysis.

### 1.2 Formal CSP formulation

Let $C$ be the set of components, $U$ the set of deployment units, and
$\mathrm{dom}: U \to D$ the failure-domain assignment. For each component
$c \in C$ with $r_c = \text{minReplicas}(c)$:

* **Variable**: a placement set $X_c \subseteq U$.
* **Unit-set domain**:

$$
\mathcal{D}_c = \left\{ S \subseteq U \;\middle|\; |S| = \max(1, r_c)
\;\wedge\; \left|\{\mathrm{dom}(u) \mid u \in S\}\right| \ge r_c \right\}.
$$

  The solver enumerates `itertools.combinations(unit_ids, max(1, r_c))` and
  keeps exactly those combinations spanning at least $r_c$ distinct failure
  domains. If $r_c > |D|$ or $r_c > |U|$, the problem is rejected up front
  with a structured UNSAT diagnosis (`insufficient-failure-domains` or
  `insufficient-deployment-units`).
* **Separation constraints**: for each requirement $(a,b,\text{kind})$:

$$
\begin{aligned}
\text{differentUnits}:&\quad X_a \cap X_b = \varnothing,\\
\text{differentDomains}:&\quad X_a \cap X_b = \varnothing
\;\wedge\; \mathrm{dom}(X_a) \cap \mathrm{dom}(X_b) = \varnothing,
\end{aligned}
$$

  where $\mathrm{dom}(X) = \{\mathrm{dom}(u) \mid u \in X\}$. In the
  implementation `placement_conflicts` always rejects shared units and
  additionally rejects shared domains when `kind == "differentDomains"`.
  Self-separation (`first == second`) is rejected before search.
* **Trust monotonicity**: for every connector $k$ from client $c$ to server
  $s$ with distinct trust zones, let $\tau(z)$ be the zone trust level. The
  constraint is

$$
\tau(\mathrm{zone}(c)) \le \tau(\mathrm{zone}(s)).
$$

  A violation is an UNSAT `trust-downgrade`; a missing trust level is
  `unknown-trust-zone`; a connector whose client and server are the same
  component is `self-connector`.

### 1.3 Backtracking solver and UNSAT diagnosis

`solve_placements` performs:

1. **Pre-checks** — no units (`insufficient-deployment-units`), self
   separation (`self-separation`), per-component domain/unit feasibility
   (`insufficient-failure-domains`, `insufficient-deployment-units`), and
   candidate enumeration.
2. **Variable ordering** — most constrained first:

$$
\text{order} = \operatorname{sort}\Bigl(c \mapsto
\bigl(-r_c,\; -\#\{\text{separation constraints touching } c\},\;
\text{declaration index}\bigr)\Bigr).
$$

3. **Backtracking with forward checking** — for each candidate $S \in
   \mathcal{D}_c$, check conflicts with already assigned components; assign
   $X_c = S$; then verify every unassigned component still has at least one
   candidate compatible with the partial assignment. If not, undo and try the
   next candidate.
4. **Conflict tracking** — `failure_state` records the failing component and
   the indices of conflicting separation requirements. If search exhausts,
   the solver raises `UnsatisfiableError` with a structured diagnosis:

```json
{
  "status": "unsat",
  "reason": "separation-infeasible",
  "message": "Cannot place component 'orders': separation constraints separationRequirements[0] and replica/domain requirements are mutually infeasible.",
  "component": "orders",
  "constraint": "separationRequirements[0]",
  "details": {
    "separationRequirements": [...],
    "availableFailureDomains": [...],
    "deploymentUnits": [...],
    "components": [...]
  }
}
```

Reasons include `insufficient-deployment-units`, `self-separation`,
`insufficient-failure-domains`, `separation-infeasible`, `no-valid-placement`,
`self-connector`, `unknown-trust-zone`, and `trust-downgrade`. Placements are
emitted deterministically in component declaration order and unit declaration
order.

### 1.4 Connectivity, gateways, layers, and architecture assembly

`_synthesize_connectivity` turns each connector `cid` into:

* client port `{client}.{cid}.req` (`required`) and server port
  `{server}.{cid}.prov` (`provided`), appending `_` if an id collides;
* a `PortContract` on **both** ports with the connector's contract name,
  major, and minor;
* a `Connector` joining those ports with the declared `mode`;
* for every cross-zone connector (after the trust-monotonicity check), an
  approved `ZoneGateway`:

```json
{"connector": "<cid>", "approved": true,
 "approver": "<requirements.approver>",
 "expiresAt": "<asOf + 31536000>"}
```

  where `HORIZON_SECONDS = 365 * 24 * 60 * 60`.

`_compute_layer_ranks` assigns non-negative ranks to layers so that every
module dependency `source -> target` satisfies
$\text{rank}(\text{source}) \ge \text{rank}(\text{target})$. It condenses
strongly connected components with Kosaraju's algorithm (cyclic layer
constraints collapse to equal rank), seeds ranks from optional `layers`
overrides, and relaxes longest paths on the condensed DAG.

`_build_architecture` assembles the full 47-field model:

* **Principals** — supplied principals plus every component/goal/decision
  owner and the gateway approver, auto-declared with default kind `team`
  (approver `role`);
* **Stores** — `storeOwners` from each store's owner, `writes` only from the
  owner to its store, `reads` from declared readers, and
  `dataClassifications`;
* **Deployment** — environments, failure domains, units, `environmentUnits`,
  `unitDomains`; a production environment with no unit gets a generated
  `<env>-default-unit` (and a `default-domain` if no failure domain exists);
* **Goals and evidence** — one scenario per goal, one `evidence-<scenario>`
  source, one `ff-<scenario>` fitness function, optional
  `scenarioThresholds`, and a passing assessment with:
  * `recordedAt = asOf`, `expiresAt = asOf + HORIZON_SECONDS`;
  * `observed` defaulting to the threshold target when a threshold exists;
  * `artifactDigest = "sha256:" + sha256("assessment:<sid>:<modelVersion>:<source>")`;
  * `commit = sha256("commit:<sid>:<source>")[:40]`;
  * `issuer = source_id`;
  * `signature = "synthesized-attestation-not-verified"` (a placeholder that
    must be replaced by `sign-evidence` before `--verified`);
* **Decisions** — decision records (`status: accepted`, rationale) and links;
* **Modules/layers** — modules and layers from components, module
  dependencies derived from cross-module connectors, and computed layer
  ranks;
* **Lifecycle/artifacts** — every component active since 0, with
  `ComponentArtifact` version and digest (supplied or
  `"sha256:" + sha256("component:<id>:<version>")`);
* **Security** — trust zones, component zones, clearances, classifications,
  and synthesized zone gateways;
* empty `migrations`, `waivers`, `declassifiers`, `connectorProtocols`,
  `attesters` (the walkthrough adds the last two/three explicitly when
  targeting `--verified`).

### 1.5 Pareto frontier and weighted robust dominance

For design options $O$ and goals $G$, let
$\mathrm{sat}(o) \subseteq G$ be the option's declared satisfied goals.

**Strict Pareto dominance** (`pareto_frontier`):

$$
o_1 \succ_P o_2 \iff
\mathrm{sat}(o_2) \subseteq \mathrm{sat}(o_1)
\;\wedge\;
\exists g \in \mathrm{sat}(o_1) \setminus \mathrm{sat}(o_2).
$$

An option is on the Pareto frontier iff no other option dominates it;
`dominatedBy[o]` lists its dominators.

**Weighted interval utility** (`_weighted_analysis`): each option has
per-goal score intervals $[l_{o,g}, u_{o,g}]$ and each goal has weight
$w_g$. The utility interval is

$$
L(o) = \sum_{g \in G} w_g l_{o,g}, \qquad
U(o) = \sum_{g \in G} w_g u_{o,g}.
$$

**Robust dominance**:

$$
o_1 \succ_R o_2 \iff
o_1 \ne o_2 \;\wedge\; L(o_1) \ge U(o_2) \;\wedge\; U(o_1) > U(o_2).
$$

That is, $o_1$ beats $o_2$ even in the worst case for $o_1$ against the best
case for $o_2$. The weighted frontier contains options with no robust
dominator; `robustRanking` sorts by

$$
\bigl(-U(o),\; -L(o),\; \text{declaration index}\bigr).
$$

The synthesis report (`--report-out`) includes `status`, `accepted`, `asOf`,
`modelVersion`, `placements`, `zoneGateways`, `pareto`/`paretoFrontier`,
`weighted`/`weightedFrontier`/`weightedUtilities`/`robustDominates`/
`robustRanking`, `robustDominance`, and `verification`.

### 1.6 CEGIS loop

```text
requirements.json
      │  synthesize()
      ▼
architecture.json ──► architecture-check validate-architecture
      ▲                  --as-of N --profile strict --format json
      │                         │
      │                         ├─ accepted=true ──► done (exit 0)
      │                         │
      │                         └─ accepted=false
      │                                │ parse policyViolations,
      │                                │ validationProblems,
      │                                │ diagnosticIssues
      │                                ▼
      └──────── repair_architecture(current, report, requirements)
                       (deterministic counterexample-guided repair)
                       repeat up to --max-iters (default 5)
```

Mechanics in `cegis_verify`:

1. Write the current model to `--out` (or a temporary file).
2. Run `architecture-check validate-architecture MODEL --as-of N --<profile>
   --format json` via `validate_architecture_with`.
3. Parse stdout (falling back to stderr) as JSON; record an iteration entry
   with `iteration`, `accepted`, `returncode`, and counts of
   `policyViolations`, `validationProblems`, and `diagnosticIssues`.
4. If `report.accepted` and `returncode == 0`, stop and mark accepted.
5. Otherwise call `repair_architecture(current, report, requirements)` and
   repeat.

`repair_architecture` walks `_violation_pairs` over `policyViolations`,
`validationProblems`, and `diagnosticIssues`, dispatches on the violation
tag, and applies deterministic repairs. The repair helpers cover ownership
and principal entries, evidence sources and assessment metadata, pass
assessments, component/goal metadata, scenario thresholds, modules,
connectivity, decision metadata, port contracts and alignment, gateways,
environment/failure-domain/unit declarations, production units, threshold
issues, coverage shortfalls, kernel axioms, duplicate entities, dangling
references, invalid constraints, and goal alignment. Repairs are idempotent
and never invent undeclared principals or owners.

`cegis_verify` returns `(final_arch, verification)` where `verification`
contains `accepted`, `binary`, `profile`, `asOf`, `iterations`,
`maxIterations`, `history`, and `finalReport`. `CegisArchitecture` exposes
`accepted`, `verification`, `iterations`, `history`, and `finalReport` as
virtual keys without polluting the JSON model. Note that CEGIS repairs the
model against the selected policy profile; it does **not** sign evidence or
add attesters/declassifiers, so a `--verified` run still needs the explicit
attester/declassifier/sign-evidence steps shown in §3.

---

## 2. Complete Repository Architecture Map

### 2.1 Directory and module map

```mermaid
flowchart TD
  subgraph Lean["architecture-lean/ (Lean 4.37.1 library + CLI)"]
    K["Kernel/<br/>Syntax · Axioms · Witness · Consistency · Independence"]
    S["Semantics/<br/>Evidence · Diagnostics · Validation · Modules · Contracts<br/>Deployment · Security · Quantitative · Governance · Runtime<br/>Weighted · Tradeoffs · TradeReport · InformationFlow<br/>Protocols · Refinement · Conformance · Attestation · Policy"]
    SP["Specs/<br/>independent Prop specs + *_eq_true_iff reflections<br/>for every Semantics module"]
    CG["Codegen/Emit.lean<br/>K8s · SQL · TS · Rust · OpenAPI · tests"]
    IO["IO/<br/>Json.lean (strict parse/encode) · Sha256.lean"]
    EX["Examples/<br/>Valid · Issues · Tradeoffs · Validation · Assurance"]
    A["Architecture.lean<br/>root import of all modules"]
    CM["CheckMain.lean<br/>architecture-check CLI"]
    MN["Main.lean<br/>architecture-demo + crypto vectors"]
    SCH["schema/*.schema.json<br/>closed Draft 2020-12 contracts"]
    SCR["scripts/<br/>verify.sh · check_schemas.py · check_extension.py<br/>check_forbidden.py · check_doc_links.py · AxiomAudit.lean"]
    DOC["docs/01…12<br/>this documentation set"]
  end

  subgraph Tools["tools/ (zero-dependency Python)"]
    EXT["extractors/<br/>extract_code.py · extract_k8s.py<br/>extract_openapi.py · extract_all.py"]
    SYN["synthesizer/<br/>synthesize.py (CSP + Pareto + CEGIS)"]
  end

  subgraph Repo["repository root"]
    GH[".github/<br/>workflows/ci.yml · release.yml<br/>scripts/check_dco.py · test_action.cjs"]
    ACT["action.yml + dist/index.js<br/>GitHub Action wrapper"]
    SK["skills/verifiable-architecture/SKILL.md<br/>agent skill"]
    RD["README.md · CONTRIBUTING.md · SECURITY.md"]
  end

  K --> S
  S --> SP
  K --> CG
  S --> CG
  K --> IO
  S --> IO
  S --> EX
  SP --> A
  CG --> A
  IO --> A
  EX --> A
  A --> CM
  A --> MN
  CM --> SCR
  CM --> SCH
  EXT -->|"extracted.json"| CM
  SYN -->|"architecture.json"| CM
  SYN -->|"CEGIS verify"| CM
  CM -->|"emit artifacts"| EXT
  GH --> SCR
  ACT --> CM
  SK --> CM
  SK --> EXT
  SK --> SYN
```

### 2.2 Module responsibilities

| path | responsibility |
|---|---|
| `architecture-lean/Architecture/Kernel/` | `Syntax.lean` defines the 47-field `Architecture` carrier and JSON codecs; `Axioms.lean` defines the ten kernel axioms, `Holds`, `WellFormed`, `kernelOk`, and reflection lemmas; `Witness.lean` provides `baseArchitecture`; `Consistency.lean` and `Independence.lean` prove consistency and independence. |
| `architecture-lean/Architecture/Semantics/` | Executable `Bool` checks and diagnostics for evidence, validation, modules, contracts, deployment, security, quantitative thresholds, governance, runtime reconciliation, weighted trade analysis, information flow, protocols, refinement/migration, conformance, attestation, and policy/gate reports. |
| `architecture-lean/Architecture/Specs/` | Independent propositional specifications (`*Spec`) and reflection theorems (`*_eq_true_iff`) for each semantic layer; also meta-theorems such as `conforms_preserves_write_sovereignty` and `refines_preserves_write_sovereignty`. |
| `architecture-lean/Architecture/Codegen/Emit.lean` | Pure downward compiler from `Architecture` to Kubernetes, SQL RBAC, TypeScript, Rust, OpenAPI, and fitness-harness artifacts; `emitChecked` is the proof-carrying wrapper. |
| `architecture-lean/Architecture/IO/` | `Json.lean` strict unknown-key checking, default templates, parsers/encoders; `Sha256.lean` pure Lean SHA-256. |
| `architecture-lean/Architecture/Examples/` | Witness architectures and `decide` tests for valid, invalid, tradeoff, validation, and assurance cases. |
| `architecture-lean/CheckMain.lean` | The `architecture-check` CLI: `validate-architecture`, `validate-trade`, `reconcile-architecture`, `emit`, `check-conformance`, `check-refinement`, `check-migration`, `sign-evidence`, `show-policy`, `init`, `explain`, `--help`, `--version`. |
| `architecture-lean/Main.lean` | `architecture-demo` executable; checks SHA-256 and HMAC vectors at startup and prints example diagnostics/gate results. |
| `architecture-lean/schema/` | Closed JSON Schema Draft 2020-12 contracts for inputs and CLI reports; `check_extension.py` verifies field/required parity with Lean structures. |
| `architecture-lean/scripts/` | Verification pipeline: forbidden-shortcut scan, extension invariants, doc links, schema/CLI contract tests, axiom audit, pre-commit hook. |
| `tools/extractors/` | Zero-dependency deterministic extraction of code, SQL/annotations, Kubernetes YAML, and OpenAPI into an observed `Architecture` JSON plus `RuntimeObservation`s. |
| `tools/synthesizer/` | Requirements normalization, backtracking CSP placement, connectivity/gateway synthesis, Pareto/robust-dominance analysis, and CEGIS verification/repair against `architecture-check`. |
| `.github/` | CI matrix (Ubuntu/macOS/Windows), DCO check, action wrapper test, release workflow. |
| `action.yml` + `dist/index.js` | GitHub Action wrapper that downloads a pinned `architecture-check` binary (with checksum verification) and runs the requested gate command. |
| `skills/verifiable-architecture/SKILL.md` | Agent skill describing the modeling, gate, synthesis, extraction, conformance, signing, and reconciliation workflow. |
| `README.md`, `architecture-lean/README.md`, `docs/` | User guide, library guide, and the 12-chapter documentation set. |

### 2.3 Verification pipeline map (`architecture-lean/scripts/verify.sh`)

`verify.sh` runs with `set -euo pipefail`, puts `$HOME/.elan/bin` on `PATH`,
and executes these steps in order:

| step | command | invariant enforced | typical speed |
|---|---|---|---|
| 1 | `python3 scripts/check_forbidden.py --self-test` and `check_forbidden.py .` | No `axiom`, `sorry`, `sorryAx`, `admit`, `native_decide`, or `ofReduceBool` in any project `.lean` file; scanner is comment/string-aware and self-tested. | sub-second |
| 2 | `python3 scripts/check_extension.py .` | Every `Architecture` field has a default; `KernelAxiom` constructors, `kernelAxioms`, `checkAxiom`, and labels agree; consistency/independence theorems exist; every `Architecture/*.lean` module is reachable from `Architecture.lean`; schema properties/required fields match Lean structures; every example fixture is exercised; `AxiomAudit.lean` mentions core theorems. | ~1 second |
| 3 | `python3 scripts/check_doc_links.py` | Every relative Markdown link across the repository resolves to an existing file. | sub-second |
| 4 | `lake build` | The Lean library and examples compile; the build output is scanned for `declaration uses 'sorry'` warnings and fails if any appear. | seconds incremental; ~1–2 minutes cold |
| 5 | `lake build architecture-check` | The CLI binary builds. | seconds incremental |
| 6 | `lake env lean scripts/AxiomAudit.lean` + Python guard | Every audited theorem depends only on Lean's standard axioms `propext`, `Classical.choice`, `Quot.sound` (or none); at least one audit result is produced. | seconds |
| 7 | `lake exe architecture-demo > /dev/null` | Runtime SHA-256 NIST vectors and HMAC-SHA256 RFC 4231 vectors pass; demo runs end to end. | sub-second |
| 8 | `python3 scripts/check_schemas.py` | Independent Draft 2020-12 subset validator checks fixtures, CLI reports/errors/baselines/policies/formats (JSON, pretty, SARIF, JUnit), `--verified`/`sign-evidence`/`emit`/conformance/refinement/migration contracts, a 200-component model under 5 s, and a >100 KB SHA-256 input matching `hashlib` under 5 s. | seconds (many CLI invocations) |
| 9 | CLI smoke | `--version` contains `1.0.0`; `--help` mentions `validate-architecture`; strict/pretty validation, trade validation, reconciliation, and `init` all succeed on fixtures. | sub-second |

CI (`.github/workflows/ci.yml`) runs the same `./scripts/verify.sh` on
Ubuntu, macOS, and Windows, plus a DCO sign-off check on pull requests and a
Node test of the GitHub Action wrapper (`node .github/scripts/test_action.cjs`).
The pre-commit hook (`scripts/pre_commit_check.sh`) validates changed JSON
architecture/trade-study files at the current clock time.

---

## 3. End-to-End Copy-Pasteable Walkthrough

This walkthrough runs from the repository root. It uses a fixed trusted time
`AS_OF=1735689600` (2025-01-01T00:00:00Z) so every timestamp is
reproducible. The synthesizer sets assessment and gateway expiry to
`AS_OF + 365 days`.

### 3.0 Prerequisites

```bash
REPO="$PWD"
cd architecture-lean
export PATH="$HOME/.elan/bin:$PATH"
lake build architecture-check
cd ..
CLI="$REPO/architecture-lean/.lake/build/bin/architecture-check"
AS_OF=1735689600
mkdir -p /tmp/va-walkthrough
cd /tmp/va-walkthrough
```

### 3.1 Write a small requirements JSON

```bash
cat > requirements.json <<'JSON'
{
  "asOf": 1735689600,
  "modelVersion": 1,
  "approver": "team-compliance",
  "principals": [
    {"id": "team-web", "kind": "team"},
    {"id": "team-orders", "kind": "team"},
    {"id": "team-compliance", "kind": "role"}
  ],
  "components": [
    {
      "id": "web",
      "owner": "team-web",
      "zone": "edge",
      "clearance": "publicData",
      "minReplicas": 2,
      "module": "web-mod",
      "layer": "application",
      "artifactVersion": 1,
      "digest": "sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
    },
    {
      "id": "orders",
      "owner": "team-orders",
      "zone": "core",
      "clearance": "confidentialData",
      "minReplicas": 2,
      "module": "orders-mod",
      "layer": "domain",
      "artifactVersion": 1,
      "digest": "sha256:bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
    }
  ],
  "stores": [
    {
      "id": "orders.db",
      "owner": "orders",
      "classification": "confidentialData",
      "readers": ["orders"]
    }
  ],
  "connectors": [
    {
      "id": "web-to-orders",
      "clientComponent": "web",
      "serverComponent": "orders",
      "mode": "sync",
      "contractName": "orders-api",
      "contractMajor": 1,
      "contractMinor": 2
    }
  ],
  "trustZones": [
    {"id": "edge", "trustLevel": 0},
    {"id": "core", "trustLevel": 2}
  ],
  "environments": [{"id": "prod", "kind": "production"}],
  "failureDomains": [
    {"id": "zone-a", "kind": "zone"},
    {"id": "zone-b", "kind": "zone"},
    {"id": "zone-c", "kind": "zone"},
    {"id": "zone-d", "kind": "zone"}
  ],
  "deploymentUnits": [
    {"id": "prod-a", "environment": "prod", "domain": "zone-a"},
    {"id": "prod-b", "environment": "prod", "domain": "zone-b"},
    {"id": "prod-c", "environment": "prod", "domain": "zone-c"},
    {"id": "prod-d", "environment": "prod", "domain": "zone-d"}
  ],
  "separationRequirements": [
    {"first": "web", "second": "orders", "kind": "differentDomains"}
  ],
  "goals": [
    {
      "id": "g-latency",
      "priority": "critical",
      "owner": "team-orders",
      "scenario": "checkout-latency",
      "threshold": {"unit": "ms", "op": "atMost", "target": 150},
      "observed": 120
    }
  ],
  "decisions": [
    {
      "id": "d-sync-checkout",
      "owner": "team-orders",
      "rationale": "Synchronous checkout keeps orders explicit.",
      "target": "orders",
      "targetKind": "component"
    }
  ]
}
JSON
```

### 3.2 Synthesize and CEGIS-verify under strict policy

```bash
python3 "$REPO/tools/synthesizer/synthesize.py" \
  --requirements requirements.json \
  --out architecture.json \
  --verify-with "$CLI" \
  --profile strict \
  --max-iters 5 \
  --report-out synthesis-report.json
```

Expected: exit `0`; `synthesis-report.json` has `"status": "sat"` and
`"verification": {"accepted": true, ...}`. The solver places `web` and
`orders` in two units each spanning two distinct failure domains, with no
shared domain between them, and synthesizes an approved gateway for the
cross-zone `web-to-orders` connector.

### 3.3 Add the verified-policy metadata and sign evidence

The synthesizer leaves `attesters`, `declassifiers`, and `connectorProtocols`
empty and writes a placeholder signature. For `--verified` we declare:

* an `Attester` whose `id` matches the assessment issuer
  (`evidence-checkout-latency`) and whose `publicKey` is the shared secret;
* a `Declassifier` on `web-to-orders` because the synchronous connector
  allows the confidential `orders` data to flow back to the public-clearance
  `web` component; the declassifier blocks rank `confidentialData` and
  downgrades to `publicData` with a declared approver and expiry;
* a `ConnectorProtocol` for the synchronous connector (optional for
  `protocolsOk`, but explicit is clearer).

```bash
SECRET="walkthrough-shared-secret"
python3 - <<'PY'
import json
with open("architecture.json") as f:
    arch = json.load(f)
arch["attesters"] = [{
    "id": "evidence-checkout-latency",
    "publicKey": "walkthrough-shared-secret",
    "algorithm": "hmac-sha256",
}]
arch["declassifiers"] = [{
    "connector": "web-to-orders",
    "maxSourceClassification": "confidentialData",
    "targetClassification": "publicData",
    "approver": "team-compliance",
    "expiresAt": 1767225600,
}]
arch["connectorProtocols"] = [{
    "connector": "web-to-orders",
    "delivery": "atMostOnce",
    "idempotent": True,
    "ordered": True,
}]
with open("architecture-unsigned.json", "w") as f:
    json.dump(arch, f, indent=2, sort_keys=True)
    f.write("\n")
PY

"$CLI" sign-evidence architecture-unsigned.json \
  --key "$SECRET" --algorithm hmac-sha256 \
  --output signed.json
```

`sign-evidence` replaces the placeholder with
`hmac-sha256:<64-hex>` over the canonical pipe-delimited payload for every
assessment.

### 3.4 Validate under the verified profile

```bash
"$CLI" validate-architecture signed.json \
  --as-of "$AS_OF" --verified --format pretty
```

Expected: `result: ACCEPTED`, `accepted=true`, no policy violations. This
runs the strict policy plus transitive information-flow control, protocol
safety, and cryptographic attestation verification.

### 3.5 Emit all downward artifacts

```bash
"$CLI" emit signed.json \
  --as-of "$AS_OF" --verified --target all --out-dir generated
```

Expected: exit `0`, JSON envelope with `"emitted": true`, `"accepted": true`,
`"artifactCount"` matching the artifact list, and SHA-256 digests for every
file. The tree contains:

```text
generated/
  k8s/network-policies.yaml
  k8s/deployments.yaml
  sql/store-sovereignty.sql
  typescript/ports/web.ts
  typescript/ports/orders.ts
  typescript/architecture-boundaries.json
  rust/Cargo.toml
  rust/crates/web/{Cargo.toml,src/lib.rs,src/ports.rs}
  rust/crates/orders/{Cargo.toml,src/lib.rs,src/ports.rs}
  openapi/orders.web-to-orders.prov.json
  tests/fitness-harness.json
```

### 3.6 Extract observed facts from the generated tree

```bash
python3 "$REPO/tools/extractors/extract_all.py" \
  --repo generated \
  --k8s generated/k8s \
  --openapi generated/openapi \
  --out extracted.json \
  --as-of "$AS_OF"
```

The extractor scans the generated TypeScript/Rust sources, Kubernetes
manifests, and OpenAPI stubs. The OpenAPI stubs carry `x-arch-owner` and
`x-arch-port`, so the provided port `orders.web-to-orders.prov` and its
contract `orders-api 1.2` round-trip exactly. Kubernetes labels recover the
components `web` and `orders`; the generated SQL `GRANT` statements do not
match the extractor's DML regexes, so no undeclared store accesses are
fabricated.

### 3.7 Check formal conformance

```bash
"$CLI" check-conformance signed.json extracted.json --format pretty
```

Expected: `result: ACCEPTED conforms=true`, `issues: none`. The extracted
components, provided port, and port contract are all declared in `signed.json`
with matching owner/direction/name/major/minor. If you add a rogue component,
a direct write to `orders.db` by `web`, or an undeclared module import to
`extracted.json`, the command exits `1` and reports
`undeclaredComponent`, `undeclaredStoreWrite`, or
`undeclaredModuleDependency`.

### 3.8 Check a safe expand-and-contract migration step

Create a copy of the signed model with the provided port contract bumped by a
compatible minor version (`1.2 → 1.3`):

```bash
python3 - <<'PY'
import json
with open("signed.json") as f:
    arch = json.load(f)
for port in arch["ports"]:
    if port["direction"] == "provided":
        for contract in arch["portContracts"]:
            if contract["port"] == port["id"]:
                contract["minor"] += 1
with open("bumped.json", "w") as f:
    json.dump(arch, f, indent=2, sort_keys=True)
    f.write("\n")
PY

"$CLI" check-migration signed.json bumped.json --format pretty
```

Expected: `result: ACCEPTED safe=true`, `stepCount=1`, `stepIssues: none`.
The client contract stays at `1.2`, the server contract moves to `1.3`;
`contractsCompatible` accepts the minor expansion, no provided port is
removed, and no store ownership changes. Changing the server major to `2.0`
would produce `breakingContractChange` and exit `1`.

### 3.9 Reconcile runtime observations

Generate observations that match the declared placements, artifact versions,
digests, and environments (this is what a trusted collector would report):

```bash
python3 - <<'PY'
import json
with open("signed.json") as f:
    arch = json.load(f)
as_of = arch["asOf"]
artifacts = {a["component"]: a for a in arch["componentArtifacts"]}
env_by_unit = {e["unit"]: e["environment"] for e in arch["environmentUnits"]}
observations = []
for p in arch["placements"]:
    c, u = p["component"], p["unit"]
    a = artifacts[c]
    observations.append({
        "component": c,
        "unit": u,
        "artifactVersion": a["version"],
        "environment": env_by_unit[u],
        "digest": a["digest"],
        "source": "walkthrough-collector",
        "collectedAt": as_of,
    })
with open("observations.json", "w") as f:
    json.dump(observations, f, indent=2, sort_keys=True)
    f.write("\n")
PY

"$CLI" reconcile-architecture signed.json observations.json \
  --as-of "$AS_OF" --verified --max-observation-age 3600 --format pretty
```

Expected: `result: CLEAN`, `architectureValid=true`, `gateAccepted=true`,
`clean=true`, no runtime issues. The observations cover every declared
placement, match the expected artifact version and digest, name the declared
environment, carry a source, and are fresh at `--as-of`.

> Note: `extract_all.py --observations-out` can also produce observations
> directly from Kubernetes manifests. The emitted `Deployment` names are
> component names and carry no `namespace`, so those observations describe
> the generated manifests rather than the model's deployment-unit names and
> environments; use a collector that maps workloads to declared units and
> environments for a clean reconciliation against the model.

### 3.10 What each step proved

| step | command | result |
|---|---|---|
| synthesis | `synthesize.py --verify-with ... --profile strict` | placement CSP SAT; model accepted by strict gate |
| signing | `sign-evidence --key ...` | every assessment carries `hmac-sha256:` over the canonical payload |
| verification | `validate-architecture --verified` | strict + IFC + protocol safety + attestation accepted |
| compilation | `emit --target all` | gate-accepted model compiled to 6 artifact families |
| extraction | `extract_all.py` | deterministic observed facts from code/K8s/OpenAPI |
| conformance | `check-conformance` | extracted facts ⊆ declared facts; no drift |
| migration | `check-migration` | adjacent step is expand-and-contract safe |
| reconciliation | `reconcile-architecture --verified` | runtime observations match the model and gate is clean |

---

## 4. Summary

* The synthesizer solves a finite CSP over placement sets with unit-set
  domains, failure-domain cardinality, separation, and trust-monotonicity
  constraints, reports structured UNSAT diagnoses, and ranks options with
  strict Pareto and robust interval dominance.
* The CEGIS loop closes the gap between a synthesized model and the strict
  policy gate by parsing structured violations and applying deterministic
  repairs until acceptance or `--max-iters`.
* The repository separates the Lean kernel, semantic checks, independent
  specifications, pure code generation, I/O, and CLI from zero-dependency
  Python extractors and synthesizer; `scripts/verify.sh` enforces the proof,
  schema, CLI, and documentation invariants.
* The walkthrough exercises the complete verified software factory loop:
  requirements → synthesis → signing → `--verified` gate → `emit` →
  extraction → conformance → migration safety → reconciliation.

For the cryptographic primitives, compiler translation table, extractor
details, and conformance reflection theorems, see
[11-cryptography-codegen-and-conformance.md](11-cryptography-codegen-and-conformance.md).
For the CLI flags and report envelopes, see
[06-json-cli-policy.md](06-json-cli-policy.md). For the proof boundary, see
[03-soundness-and-limits.md](03-soundness-and-limits.md).
