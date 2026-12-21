<p align="center">
  <img src="assets/banner.png" alt="Verifiable Architecture" width="100%">
</p>

# Verifiable Architecture

A Lean 4 library and CLI for checking software architecture models. Describe components, owners, interfaces, data stores, deployments, goals, evidence, policies, and trade-offs as JSON. The checker validates the model, runs a policy gate at a trusted time, and reports findings.

## Install

Linux x86_64 release binary:

```bash
curl -fsSL https://github.com/ydnba-codes/verifiable-architecture/releases/download/v1.0.0/architecture-check-linux-x86_64 \
  -o architecture-check
chmod +x architecture-check
./architecture-check --version
```

Other assets: `architecture-check-macos-arm64`, `architecture-check-macos-x86_64`, `architecture-check-windows-x86_64.exe`, `SHA256SUMS`, `SBOM.cdx.json`.

Build from source:

```bash
git clone https://github.com/ydnba-codes/verifiable-architecture.git
cd verifiable-architecture/architecture-lean
export PATH="$HOME/.elan/bin:$PATH"
lake build architecture-check
./scripts/verify.sh
```

The toolchain is pinned in `lean-toolchain` (Lean 4.37.1). `lake` installs it through elan.

## Use

```bash
./architecture-check init --output architecture.json

./architecture-check validate-architecture architecture.json \
  --as-of "$(date +%s)" --standard

./architecture-check validate-architecture architecture.json \
  --as-of "$(date +%s)" --strict --format pretty

./architecture-check validate-architecture architecture.json \
  --as-of "$(date +%s)" --policy policy.json

./architecture-check validate-trade study.json \
  --as-of "$(date +%s)" --strict

./architecture-check reconcile-architecture architecture.json observations.json \
  --as-of "$(date +%s)" --strict --max-observation-age 3600
```

`--as-of` is required and replaces the model's `asOf` value.

### Exit codes

| Code | Meaning |
|---|---|
| `0` | Accepted or clean |
| `1` | Rejected, policy failure, or runtime drift |
| `2` | Usage error |
| `3` | File read or write error |
| `4` | JSON parse, unknown-key, or decode error |

Reports go to stdout or `--output FILE`. Errors go to stderr as JSON.

### Options

```text
--minimal | --standard | --strict   Policy preset (default: standard)
--profile NAME                     minimal, standard, or strict
--policy FILE                      Partial policy JSON overlaid on standard
--as-of UNIX                       Trusted verification time
--format json|pretty|sarif|junit   Output format
--output FILE                      Write output to a file
--baseline FILE                    Accept fingerprinted legacy findings
--write-baseline FILE              Write current findings as a baseline
--max-observation-age SECONDS      Observation freshness limit
--allow-unknown-fields             Disable unknown-key rejection
```

`validate-architecture -` reads stdin. Flags can appear in any order. `init`, `show-policy`, `explain CODE`, `--help`, and `--version` are also available.

## Models

JSON schemas live in `architecture-lean/schema/`. Unknown keys are rejected at every object level. Optional fields are filled from defaults; required array-element fields are not.

`--strict` adds checks for evidence expiry and binding fields, observed units, gateways with approver and expiry, trust-zone downgrades, production failure domains, decision acceptance status, and metadata coverage. See `architecture-lean/docs/06-json-cli-policy.md`.

Results are about the submitted model and evidence. The CLI does not extract models from source code, verify signatures, authenticate runtime observations, or prove unmodeled properties. See `architecture-lean/docs/03-soundness-and-limits.md`.

## CI

- GitHub Action: `action.yml` (downloads a release binary and verifies `SHA256SUMS`)
- Pre-commit: `.pre-commit-hooks.yaml`
- Container: `Dockerfile`
- SARIF and JUnit output: `--format sarif` and `--format junit`

## Documentation

| Document | Contents |
|---|---|
| [Lean library README](architecture-lean/README.md) | Build, CLI, modules, Lean API |
| [Kernel Axioms](architecture-lean/docs/01-axioms.md) | Carrier and ten axioms |
| [Consistency and Independence](architecture-lean/docs/02-consistency-and-independence.md) | Witnesses and independence proofs |
| [Soundness and Limits](architecture-lean/docs/03-soundness-and-limits.md) | Proved guarantees and boundaries |
| [Evidence and Trade-offs](architecture-lean/docs/04-evidence-and-tradeoffs.md) | Evidence status, diagnostics, dominance |
| [Coverage](architecture-lean/docs/05-coverage.md) | Architecture practice mapping |
| [JSON, CLI, and Policy](architecture-lean/docs/06-json-cli-policy.md) | Schemas, commands, policy, waivers, runtime |
| [API Reference](architecture-lean/docs/07-api-reference.md) | Modules, types, theorems |
| [Extending the Library](architecture-lean/docs/08-extending.md) | Adding fields, checks, policies, axioms |
| [Agent Skill](SKILL.md) | Agent workflow |

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md). Sign commits with `git commit -s`.

## License

See [LICENSE](LICENSE).
