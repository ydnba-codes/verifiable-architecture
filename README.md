<p align="center">
  <img src="assets/banner.png" alt="Verifiable Architecture" width="100%">
</p>

# Verifiable Architecture

Most software architectures live in stale slide decks and team folklore. **Verifiable Architecture** turns your system's structure, ownership, security boundaries, protocols, deployments, and quality goals into a finite model checked by a **pure Lean 4 kernel** (zero `sorry`, zero external Lean dependencies, 637 machine-checked theorems).

Once a model passes the gate, the checker doesn't stop at a green checkmark—it compiles your verified architecture *downward* into Kubernetes policies, SQL single-writer RBAC, typed TypeScript/Rust ports, OpenAPI stubs, and test harnesses, and verifies your code and runtime *upward* via deterministic extractors and cryptographic attestations.

```mermaid
flowchart LR
    Req["Requirements JSON"] --> Syn["CEGIS Synthesizer\n(tools/synthesizer)"]
    Syn --> Model["architecture.json"]
    Model --> Gate{"Lean 4 Gate\n(--minimal / --standard /\n--strict / --verified)"}
    Gate -->|"reject (exit 1)"| Syn
    Gate -->|"accept (exit 0)"| Emit["architecture-check emit\n(K8s, SQL, TS, Rust,\nOpenAPI, Tests)"]
    Emit --> Repo["Code & Infra"]
    Repo --> Ext["Deterministic Extractors\n(tools/extractors)"]
    Ext --> Conf["check-conformance &\nreconcile-architecture"]
    Model --> Conf
```

---

## Start with the Agent Skill

The fastest way to use `verifiable-architecture` is through [skills/verifiable-architecture/SKILL.md](skills/verifiable-architecture/SKILL.md). Point your coding agent at a repo and ask:

```text
Use verifiable-architecture to model this repository and run the standard gate.
Use verifiable-architecture to validate this architecture under --verified and emit K8s + SQL RBAC.
Use verifiable-architecture to reconcile these runtime observations under strict policy.
```

Install the skill for your harness:

| Harness | Global Install Command | Project Path |
|---|---|---|
| **Claude Code** | `npx skills add ydnba-codes/verifiable-architecture --skill verifiable-architecture -a claude-code -g -y` | `.claude/skills/verifiable-architecture/SKILL.md` |
| **Codex** | `npx skills add ydnba-codes/verifiable-architecture --skill verifiable-architecture -a codex -g -y` | `.agents/skills/verifiable-architecture/SKILL.md` |
| **Cursor** | `npx skills add ydnba-codes/verifiable-architecture --skill verifiable-architecture -a cursor -g -y` | `.cursor/skills/verifiable-architecture/SKILL.md` |
| **OpenCode** | `npx skills add ydnba-codes/verifiable-architecture --skill verifiable-architecture -a opencode -g -y` | `.opencode/skills/verifiable-architecture/SKILL.md` |
| **Gemini CLI** | `npx skills add ydnba-codes/verifiable-architecture --skill verifiable-architecture -a gemini-cli -g -y` | `.gemini/skills/verifiable-architecture/SKILL.md` |
| **GitHub Copilot** | `npx skills add ydnba-codes/verifiable-architecture --skill verifiable-architecture -a github-copilot -g -y` | `.github/skills/verifiable-architecture/SKILL.md` |

Or install via GitHub CLI (`gh skill install ydnba-codes/verifiable-architecture verifiable-architecture --agent claude-code --scope user --pin v1.0.0`) or copy [SKILL.md](skills/verifiable-architecture/SKILL.md) directly.

---

## Run the Checker Yourself

### Install the binary or build from source

Grab a release binary (`linux-x86_64`, `macos-arm64`, `macos-x86_64`, `windows-x86_64.exe`, with `SHA256SUMS` and `SBOM.cdx.json`) from [Releases](https://github.com/ydnba-codes/verifiable-architecture/releases):

```bash
curl -fsSL https://github.com/ydnba-codes/verifiable-architecture/releases/download/v1.0.0/architecture-check-linux-x86_64 \
  -o architecture-check && chmod +x architecture-check
./architecture-check --version
```

Or build from source with Lean 4.37.1 (`lean-toolchain`):

```bash
git clone https://github.com/ydnba-codes/verifiable-architecture.git
cd verifiable-architecture/architecture-lean
export PATH="$HOME/.elan/bin:$PATH"
lake build architecture-check
./scripts/verify.sh
```

### Core CLI commands

Every gate requires `--as-of` (trusted Unix time), overriding any `asOf` inside the JSON so a model cannot backdate its own evidence expiry.

```bash
NOW="$(date +%s)"

# 1. Start from a valid template and run a gate
./architecture-check init --output architecture.json
./architecture-check validate-architecture architecture.json --as-of "$NOW" --standard --format pretty
./architecture-check validate-architecture architecture.json --as-of "$NOW" --strict
./architecture-check validate-architecture architecture.json --as-of "$NOW" --policy policy.json
./architecture-check validate-architecture architecture.json --as-of "$NOW" --verified

# 2. Sign evidence, compile artifacts, and verify code/evolution/runtime
./architecture-check sign-evidence architecture.json --key "$SECRET" --output signed.json
./architecture-check emit signed.json --as-of "$NOW" --verified --out-dir generated --target all
./architecture-check check-conformance signed.json extracted.json
./architecture-check check-refinement concrete.json abstract.json refinement-map.json
./architecture-check check-migration v1.json v2.json v3.json
./architecture-check validate-trade study.json --as-of "$NOW" --strict
./architecture-check reconcile-architecture signed.json observations.json --as-of "$NOW" --strict --max-observation-age 3600

# 3. Inspect policies and violation codes
./architecture-check show-policy --verified
./architecture-check explain --list
```

**Exit codes:** `0` accepted/clean · `1` rejected/drift · `2` usage error · `3` I/O error · `4` JSON/unknown-key/decode error.
**Formats:** `--format json` (deterministic envelope with SHA-256 hashes), `pretty`, `sarif` (SARIF 2.1.0 with per-rule IDs, fingerprints, and baseline filtering), `junit`.

### Policy profiles at a glance

| Guarantee | `--minimal` | `--standard` | `--strict` | `--verified` |
|---|:---:|:---:|:---:|:---:|
| 10 kernel axioms + structural validation + goal alignment | ✓ | ✓ | ✓ | ✓ |
| Owner principals, accepted ADRs, decision links, module layers/cycles | — | ✓ | ✓ | ✓ |
| Contracts, no self-connectors, no cross-owner reads, replicas & separation | — | — | ✓ | ✓ |
| 1-hop security zones/clearances, thresholds, full coverage, evidence expiry & binding | — | — | ✓ | ✓ |
| Transitive multi-hop IFC & declassifiers (`InformationFlow`) | — | — | — | ✓ |
| Behavioral protocols: `atLeastOnce` idempotency, saga reversal, sync deadlock freedom | — | — | — | ✓ |
| Pure Lean RFC 2104 HMAC-SHA256 / SHA-256 envelope attestation verification | — | — | — | ✓ |

### Zero-dependency companion tools & CI

- **Extractors** ([tools/extractors/extract_all.py](tools/extractors/extract_all.py)): Pure-Python static extractors for Python (`ast`), TypeScript/JS, Rust, Go, SQL/`@arch-*`, multi-doc Kubernetes YAML, and OpenAPI 3.x—producing strict `extracted.json` and `observations.json`.
- **CEGIS Synthesizer** ([tools/synthesizer/synthesize.py](tools/synthesizer/synthesize.py)): Backtracking CSP solver for replica/failure-domain/separation placements, trust-downgrade UNSAT diagnosis, Pareto frontier ranking, and counterexample-guided repair against `architecture-check`.
- **Integrations**: GitHub Action ([action.yml](action.yml)), pre-commit hook ([.pre-commit-hooks.yaml](.pre-commit-hooks.yaml)), and multi-arch non-root [Dockerfile](Dockerfile).

---

## What Is Proved vs. What Is Not

| Layer | Guarantee |
|---|---|
| **Lean 4 Kernel (637 theorems)** | Consistency & mutual independence of all 10 axioms; reflection (`Bool ↔ Prop`) for every semantic layer; unbounded walk completeness for module cycles, transitive IFC leaks, and sync deadlocks; write-sovereignty preservation under refinement and conformance; safe expand-contract migrations. |
| **Boundary Tests (510+ assertions)** | Strict JSON key checking, default merging, NIST SHA-256 & RFC 4231 HMAC-SHA256 vectors, CLI envelopes, SARIF/JUnit, waivers, baselines, extractors, and CEGIS synthesis. |
| **Outside the Checker** | Asymmetric signatures (Ed25519/Sigstore), honesty of external telemetry collectors, and dynamic runtime behavior inside component code. See [Soundness and Limits](architecture-lean/docs/03-soundness-and-limits.md). |

---

## Documentation

Twelve chapters live in `architecture-lean/docs/`:

**Using the checker**
1. [Kernel Axioms](architecture-lean/docs/01-axioms.md) — carrier ER diagram and the 10 universal rules
2. [Consistency and Independence](architecture-lean/docs/02-consistency-and-independence.md) — why the axioms are satisfiable and non-redundant
3. [Soundness and Limits](architecture-lean/docs/03-soundness-and-limits.md) — exact proof boundary
4. [Evidence and Trade-offs](architecture-lean/docs/04-evidence-and-tradeoffs.md) — 3-valued goal logic, Pareto dominance, interval utilities
5. [Coverage](architecture-lean/docs/05-coverage.md) — what the model checks vs. leaves out
6. [JSON, CLI, and Policy](architecture-lean/docs/06-json-cli-policy.md) — commands, profiles, waivers, baselines, reconciliation

**Mathematics & formal proofs**
7. [API Reference](architecture-lean/docs/07-api-reference.md) — every Lean module, definition, and theorem
8. [Extending the Library](architecture-lean/docs/08-extending.md) — adding fields, checks, policies, or axioms safely
9. [Mathematical Foundations](architecture-lean/docs/09-mathematical-foundations.md) — multi-sorted structure, Boolean reflection, pigeonhole walk-completeness, TCB
10. [Information Flow, Protocols, and Evolution](architecture-lean/docs/10-information-flow-protocols-and-evolution.md) — DIFC non-interference, sync deadlock freedom, refinement, zero-downtime migrations

**Compiler, extractors & synthesizer**
11. [Cryptography, Codegen, and Conformance](architecture-lean/docs/11-cryptography-codegen-and-conformance.md) — SHA-256/HMAC, gate-enforced `emit`, extractors, lossless conformance round-trip
12. [Synthesizer and Architecture Walkthrough](architecture-lean/docs/12-synthesizer-and-architecture-walkthrough.md) — CSP/CEGIS solver, full repo map, copy-pasteable end-to-end walkthrough

See also the [Lean library README](architecture-lean/README.md).

## Contributing & License

See [CONTRIBUTING.md](CONTRIBUTING.md) (sign commits with `git commit -s`) and [LICENSE](LICENSE).
