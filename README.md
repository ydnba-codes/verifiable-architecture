<p align="center">
  <img src="assets/banner.png" alt="Verifiable Architecture" width="100%">
</p>

# Verifiable Architecture

Most software architectures live in stale slide decks and team folklore. **Verifiable Architecture** turns your system's structure, ownership, security boundaries, protocols, deployments, and quality goals into a finite model checked by a **pure Lean 4 kernel** (zero `sorry`, zero external Lean dependencies, 634 machine-checked theorems).

It does **not** generate application code or claim to formally verify arbitrary implementation code—that problem is far broader than this repository. Instead, pair the checker with the `verifiable-architecture` agent skill *while developing your code* so your coding agent keeps modules, interfaces, data access, and deployments aligned with the verified architecture, backed by deterministic extractors, conformance checks, and runtime reconciliation.

```mermaid
flowchart LR
    Req["Requirements JSON"] --> Syn["CEGIS Synthesizer\n(tools/synthesizer)"]
    Syn --> Model["architecture.json"]
    Model --> Gate{"Lean 4 Gate\n(--minimal / --standard /\n--strict / --verified)"}
    Gate -->|"reject (exit 1)"| Syn
    Gate -->|"accept (exit 0)"| Dev["Develop Code with\nverifiable-architecture Skill\n(aligned, not code-verified)"]
    Dev --> Repo["Code & Infra"]
    Repo --> Ext["Deterministic Extractors\n(tools/extractors)"]
    Ext --> Conf["check-conformance &\nreconcile-architecture"]
    Model --> Conf
```

---

## Start with the Agent Skill

The fastest way to use `verifiable-architecture` is through [skills/verifiable-architecture/SKILL.md](skills/verifiable-architecture/SKILL.md). Point your coding agent at a repo and ask:

```text
Use verifiable-architecture to model this repository and run the standard gate.
Use verifiable-architecture to implement this feature while keeping code aligned with architecture.json.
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

# 2. Sign evidence and verify conformance, evolution, trade-offs, and runtime
./architecture-check sign-evidence architecture.json --key "$SECRET" --output signed.json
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
| **Lean 4 Kernel (634 theorems)** | Consistency & mutual independence of all 10 axioms; reflection (`Bool ↔ Prop`) for every semantic layer; unbounded walk completeness for module cycles, transitive IFC leaks, and sync deadlocks; write-sovereignty preservation under refinement and conformance; safe expand-contract migrations. |
| **Boundary Tests** | Strict JSON key checking, default merging, NIST SHA-256 & RFC 4231 HMAC-SHA256 vectors, CLI envelopes, SARIF/JUnit, waivers, baselines, extractors, and CEGIS synthesis. |
| **Outside the Checker** | Code generation and formal verification of written implementation code (use the agent skill during development to stay aligned, with no guarantee that written code is formally verified), asymmetric signatures (Ed25519/Sigstore), and honesty of external telemetry collectors. See [Soundness, API & Extending](architecture-lean/docs/06-soundness-api-and-extending.md). |

---

## Documentation

Six focused chapters in `architecture-lean/docs/`, ordered from day-one usage to formal proofs and internals:

1. [Getting Started & CLI Guide](architecture-lean/docs/01-getting-started.md) — install, commands, exit codes, SARIF, and a 5-minute end-to-end walkthrough
2. [The Model & Kernel Math](architecture-lean/docs/02-the-model-and-math.md) — carrier ER diagram, 10 axioms, consistency/independence, `Bool ↔ Prop` reflection, and the pigeonhole walk-completeness proof
3. [Evidence, Trade-Offs & Policies](architecture-lean/docs/03-evidence-tradeoffs-and-policies.md) — provenance filtering, 3-valued goal logic, Pareto & interval utility charts, profiles, waivers, and baselines
4. [Security, Protocols, Evolution & Cryptography](architecture-lean/docs/04-security-protocols-and-evolution.md) — transitive DIFC non-interference, sync deadlock freedom, refinement, expand-contract migrations, and pure Lean SHA-256/HMAC-SHA256
5. [Extractors, Conformance, Reconciliation & Synthesizer](architecture-lean/docs/05-extractors-conformance-and-synthesizer.md) — deterministic extractors, conformance checking, runtime reconciliation, CSP/CEGIS synthesizer, and why codegen is intentionally out of scope
6. [Soundness, API Reference & Extending](architecture-lean/docs/06-soundness-api-and-extending.md) — TCB boundary diagram, coverage matrix, complete Lean API map, and contributor checklist

See also the [Lean library README](architecture-lean/README.md).

## Contributing & License

See [CONTRIBUTING.md](CONTRIBUTING.md) (sign commits with `git commit -s`) and [LICENSE](LICENSE).
