<p align="center">
  <img src="assets/banner.png" alt="Verifiable Architecture" width="100%">
</p>

<h1 align="center">Verifiable Architecture</h1>

<p align="center">
  <strong>Turn software architecture into a finite model you can check, explain, gate, and prove things about.</strong><br>
  A Lean 4 library, standalone JSON/CLI checker, custom policy gate, runtime reconciler, and agent workflow.
</p>

<p align="center">
  <a href="LICENSE"><img alt="License: MITNC-1.0" src="https://img.shields.io/badge/License-MITNC--1.0-red.svg"></a>
  <img alt="Lean 4" src="https://img.shields.io/badge/Lean-4.37.1-0891b2">
  <img alt="Dependencies: none" src="https://img.shields.io/badge/dependencies-none-334155">
  <img alt="Version 1.0.0" src="https://img.shields.io/badge/version-1.0.0-059669">
</p>

---

## What is Verifiable Architecture?

**Verifiable Architecture** is a practical, machine-checked way to describe software architecture and gate claims about it.

Instead of prose-only diagrams, you describe the architecture as a finite model: components and owners, interfaces and data stores, deployments, goals and evidence, decisions, modules, security zones, and trade options. The checker then answers precise questions:

- Is the description structurally complete and internally consistent?
- Is every owner, port, store, deployment placement, goal, and decision grounded?
- Is recorded evidence fresh, bounded by an expiry, version-matched, and tied to a declared source?
- Are evidence-binding fields present where strict policy requires them?
- Are goals aligned, violated, or still unverified?
- Which trade-offs are forced, which conflicts are critical, and which compromises are avoidable?
- Does the architecture pass a chosen policy profile or a custom policy file?
- Does a runtime observation set drift from declared placements, versions, digests, or freshness bounds?

The Lean 4 checker is proved against its kernel and gate entry points. The CLI adds fail-closed JSON handling, trusted-time enforcement, custom policy files, real waivers, baselines, SARIF/JUnit output, and policy-aware runtime reconciliation. The trust boundary remains explicit: evidence fields are declared by the submitter — they are checked for completeness and consistency, not cryptographically verified.

---

## Install the standalone CLI

Release binaries do not require Lean or Python on the target machine.

```bash
# Linux x86_64 (replace asset for macOS/Windows; see Releases)
curl -fsSL https://github.com/ydnba-codes/verifiable-architecture/releases/download/v1.0.0/architecture-check-linux-x86_64 \
  -o architecture-check
chmod +x architecture-check
./architecture-check --version
```

Release assets: `architecture-check-linux-x86_64`, `architecture-check-macos-arm64`, `architecture-check-macos-x86_64`, `architecture-check-windows-x86_64.exe`, `SHA256SUMS`, and `SBOM.cdx.json`.

Build from source:

```bash
git clone https://github.com/ydnba-codes/verifiable-architecture.git
cd verifiable-architecture/architecture-lean
# Pinned elan v4.1.2 asset + checksum (Linux x86_64 example; use .zip on Windows)
curl -fsSL https://github.com/leanprover/elan/releases/download/v4.1.2/elan-x86_64-unknown-linux-gnu.tar.gz -o /tmp/elan.tar.gz
echo "f81c2e48c1588d4612cd2c8851947898a45ac8d72748a07dff3a5694f1cf589b  /tmp/elan.tar.gz" | sha256sum -c -
mkdir -p /tmp/elan-install && tar -xzf /tmp/elan.tar.gz -C /tmp/elan-install
/tmp/elan-install/elan-init -y --default-toolchain none --no-modify-path
export PATH="$HOME/.elan/bin:$PATH"
lake build architecture-check
./scripts/verify.sh
```

---

## Get started

### Create a starter model

```bash
./architecture-check init --output architecture.json
./architecture-check validate-architecture architecture.json --as-of 10 --format pretty
```

`init` writes a schema-linked starter that passes the standard gate at `--as-of 10`. Edit it to describe your system.

### Gate a model with trusted time

`--as-of` is required for every gate and reconciliation command. The model's `asOf` field is overwritten by this trusted CLI value so freshness is not controlled by the submitted file.

```bash
NOW="$(date +%s)"
./architecture-check validate-architecture architecture.json --as-of "$NOW" --standard
./architecture-check validate-architecture architecture.json --as-of "$NOW" --strict
./architecture-check validate-architecture architecture.json --as-of "$NOW" --policy policy.json
```

- **Exit `0`** — accepted / clean.
- **Exit `1`** — rejected / drift / gate failure.
- **Exit `2`** — usage error.
- **Exit `3`** — I/O error.
- **Exit `4`** — JSON parse or decode error, including unknown fields.

Errors are emitted as a structured JSON envelope on `stderr`; reports go to `stdout` (or `--output FILE`).

### Strict JSON and fail-closed decoding

Unknown keys are rejected at every nesting level with a JSON Pointer such as `$.assessments[0].expires_at`. `--allow-unknown-fields` is an explicit opt-out for forward-compatible tooling. Closed JSON Schemas live in [`architecture-lean/schema/`](architecture-lean/schema/) and are validated independently by `scripts/check_schemas.py` in CI.

### Strict policy highlights

`--strict` is deliberately demanding. In addition to structural, ownership, module, contract, deployment, security, quantitative, governance, and variant checks, it requires:

- accepted `DecisionRecord.status` for decisions (proposed/rejected/superseded records do not satisfy policy);
- `expiresAt` and binding metadata (`artifactDigest`, `commit`, `issuer`) on assessments;
- observed units matching scenario threshold units;
- approved, unexpired zone gateways with a declared principal approver, and no trust-zone downgrades;
- production environments with at least one unit assigned to a failure domain;
- declared coverage for security, thresholds, replicas, lifecycle, modules, decisions, and trade options.

Evidence binding metadata is completeness-checked, not cryptographically verified. A valid signature is not validated by this CLI; treat the fields as provenance declarations unless an external verifier checks them.

### Waivers and baselines for brownfield adoption

A waiver applies only when it is unexpired at trusted `--as-of`, its optional `rule` matches the violation rule (or is omitted), and its `subject` matches a subject of the violation. Waivers are listed under `waivedPolicyViolations` in reports.

```json
{
  "id": "w-checkout-latency-expiry",
  "subject": "checkout-latency",
  "owner": "team-compliance",
  "reason": "CI evidence migration window",
  "expiresAt": 200,
  "rule": "evidenceWithoutExpiry"
}
```

For legacy debt, write and apply fingerprinted baselines:

```bash
./architecture-check validate-architecture model.json --as-of "$NOW" --write-baseline baseline.json
./architecture-check validate-architecture model.json --as-of "$NOW" --baseline baseline.json
```

A baseline accepts only the exact fingerprinted validation, policy, and goal findings recorded in it. New findings still fail, and kernel violations cannot be baselined.

### Custom policy files

`--policy FILE` overlays a partial JSON object on `PolicyProfile.standard`. The schema is [`policy-profile.schema.json`](architecture-lean/schema/policy-profile.schema.json). `show-policy` prints the resolved profile.

```bash
./architecture-check show-policy --strict
./architecture-check show-policy --strict --output policy.json
```

### Trade studies

```bash
./architecture-check validate-trade examples/verified_trade_study.json --strict --as-of 100
```

Trade-study conclusions are relative to the explored options and recorded evidence. See [JSON, CLI, and Policy](architecture-lean/docs/06-json-cli-policy.md).

### Runtime reconciliation

Runtime observations must now declare their placement coverage, source, timestamp, and (when expected) artifact digest.

```json
[
  {
    "component": "web",
    "unit": "prod-cluster",
    "artifactVersion": 1,
    "collectedAt": 95,
    "source": "prod-collector",
    "digest": "sha256:web-v1"
  }
]
```

```bash
./architecture-check reconcile-architecture architecture.json observations.json \
  --strict --as-of "$NOW" --max-observation-age 3600
```

`clean` now means **both** the selected policy gate accepted the architecture **and** reconciliation found zero issues. Reconciliation checks every declared placement, duplicate/conflicting observations, per-component artifact versions and digests, environment mismatches, source presence, collection timestamps, future timestamps, and staleness. Observations remain trusted caller input, not authenticated telemetry.

### Output formats

```text
--format json      deterministic machine report with schema/tool/input/policy SHA-256 metadata (default)
--format pretty    terminal summary
--format sarif     SARIF 2.1.0 for validate-architecture
--format junit     JUnit XML for CI test reporters
```

`--output FILE` writes any format to a file. `validate-architecture -` reads a model from stdin. Flags are order-independent.

---

## CI integration

- **GitHub Action:** [`action.yml`](action.yml) downloads the pinned release binary, runs the selected command, emits `::error` annotations for JSON findings, and preserves the CLI exit code.
- **SARIF:** use `--format sarif --output architecture.sarif` and upload with code scanning.
- **Pre-commit:** [`.pre-commit-hooks.yaml`](.pre-commit-hooks.yaml) validates changed architecture models at the current timestamp.
- **Container:** [`Dockerfile`](Dockerfile) builds a minimal image with the standalone CLI.
- **CI:** [`.github/workflows/ci.yml`](.github/workflows/ci.yml) runs verification on Linux, macOS, and Windows with pinned actions, a checksum-pinned elan installer, caching, read-only permissions, and timeouts.

---

## What is proved and what is not

- **Proved:** the ten kernel axioms are decidable, consistent, independent, and reflected by `kernelOk`; validation and gate acceptance are characterized by `iff` theorems; evidence filtering, diagnostics soundness/completeness, trade-study membership, and dominance have machine-checked theorems.
- **Executable with example tests, not full reflection:** additional layer checks (`Modules`, `Contracts`, `Deployment`, `Security`, `Quantitative`, `Governance`, `Weighted`, `Runtime`) remain decidable checks with accept/reject examples. New evidence-binding, expiry, gateway-approval, environment, and waiver behavior is executable and tested, not covered by general reflection theorems.
- **Outside the formal fragment:** source extraction, artifact-to-model truth, authenticated telemetry, cryptographic attestation verification, probability, distributed protocols, and full JSON/CLI implementation proofs.

Read [Soundness and Limits](architecture-lean/docs/03-soundness-and-limits.md) before relying on “verified” language. Good wording: “passes the strict policy gate on the submitted model at trusted `asOf`.”

---

## Repository layout

```text
.
├── README.md
├── SKILL.md                         ← agent workflow
├── CONTRIBUTING.md
├── LICENSE                          ← MITNC-1.0 (custom source-available terms)
├── CHANGELOG.md / SECURITY.md / ROADMAP.md / SUPPORT.md
├── action.yml / dist/index.js       ← Node 20 GitHub Action
├── Dockerfile / .pre-commit-hooks.yaml
├── .github/workflows/               ← multi-OS CI + tagged release workflow
└── architecture-lean/
    ├── Architecture/Kernel/         ← syntax, axioms, witnesses, proofs
    ├── Architecture/Semantics/      ← evidence, diagnostics, layers, policy, runtime
    ├── Architecture/IO/             ← strict JSON, SHA-256, defaults, encoders
    ├── CheckMain.lean               ← architecture-check CLI
    ├── Main.lean                    ← architecture-demo
    ├── docs/                        ← formal and operational documentation
    ├── examples/                    ← JSON fixtures
    ├── schema/                      ← closed Draft 2020-12 schemas + report schemas
    └── scripts/                     ← verification, schema, docs, and hook scripts
```

---

## Documentation

| Document | Contents |
|---|---|
| [Lean library README](architecture-lean/README.md) | Build, CLI, modules, Lean API |
| [Kernel Axioms](architecture-lean/docs/01-axioms.md) | Finite carrier and ten axioms |
| [Consistency and Independence](architecture-lean/docs/02-consistency-and-independence.md) | Witnesses and independence proofs |
| [Soundness and Limits](architecture-lean/docs/03-soundness-and-limits.md) | Proved guarantees and trust boundary |
| [Evidence and Trade-offs](architecture-lean/docs/04-evidence-and-tradeoffs.md) | Provenance, binding fields, diagnostics, dominance |
| [Coverage](architecture-lean/docs/05-coverage.md) | Architecture practice mapping and gaps |
| [JSON, CLI, and Policy](architecture-lean/docs/06-json-cli-policy.md) | Schemas, CLI contract, policy, waivers, baselines, runtime |
| [API Reference](architecture-lean/docs/07-api-reference.md) | Modules, functions, types, theorems |
| [Extending the Library](architecture-lean/docs/08-extending.md) | Extending fields, checks, policy, and proofs |
| [Agent Skill](SKILL.md) | Agent workflow for modeling and verification |

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md). Use DCO sign-off (`git commit -s`) and run `cd architecture-lean && ./scripts/verify.sh` before opening a PR.

## License

MIT + No Claude License (MITNC-1.0). See [LICENSE](LICENSE). This is a custom source-available license, not an OSI-approved license; organizations should clear it with their own legal/procurement process.
