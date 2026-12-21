---
name: verifiable-architecture
description: Model, validate, gate, and reconcile a software architecture with the Verifiable Architecture Lean checker. Use for architecture JSON, evidence/waiver/policy checks, trade studies, runtime reconciliation, or library changes.
---

# Verifiable Architecture

Turn the system's architecture into JSON, check it with `architecture-check`, and report what the model and evidence actually establish.

## Checker

Run `architecture-check --version` first. If it is not installed, download the release asset for the host and verify it against `SHA256SUMS`:

- Linux x86_64: `architecture-check-linux-x86_64`
- macOS arm64: `architecture-check-macos-arm64`
- macOS x86_64: `architecture-check-macos-x86_64`
- Windows x86_64: `architecture-check-windows-x86_64.exe`

Release URL: `https://github.com/ydnba-codes/verifiable-architecture/releases/download/v1.0.0/`. Make the binary executable and run `architecture-check --version`.

In a checkout of this repository, build from source instead:

```bash
cd architecture-lean
export PATH="$HOME/.elan/bin:$PATH"
lake build architecture-check
```

The binary is `.lake/build/bin/architecture-check` (`.exe` on Windows).

## Model

Collect facts from the repository, manifests, IaC, API specs, tests, dashboards, ADRs, and deployment config. Do not invent owners, evidence, or verdicts. Record unknowns as unknowns.

Start from a schema-linked template:

```bash
./architecture-check init --output architecture.json
```

The model has fields for components, owners, ports/connectors, stores/reads/writes, deployment units/placements, component artifacts, goals/scenarios/fitness functions, assessments, decisions, principals, modules/layers/contracts, environments/failure domains/replicas, trust zones/classifications/gateways, thresholds, lifecycle/waivers/migrations, and trade options.

JSON parsing is strict. Unknown keys fail with a JSON Pointer. Required array-element fields are never filled from defaults.

Key optional fields:

| Type | Optional fields |
|---|---|
| `Assessment` | `expiresAt`, `observed`, `observedUnit`, `artifactDigest`, `commit`, `issuer`, `signature` |
| `LifecycleRecord` | `replacedBy` |
| `Waiver` | `rule` |
| `ZoneGateway` | `approver`, `expiresAt` |
| `RuntimeObservation` | `environment`, `collectedAt`, `source`, `digest` |
| `ComponentArtifact` | `digest` |

## Gate

```bash
NOW="$(date +%s)"
./architecture-check validate-architecture architecture.json --as-of "$NOW" --standard
./architecture-check validate-architecture architecture.json --as-of "$NOW" --strict
./architecture-check validate-architecture architecture.json --as-of "$NOW" --policy policy.json
```

`--as-of` replaces the model's `asOf`. It is required.

Profiles:

- `minimal`: kernel, validation, `archOk`; owner-principal, waiver, and retirement policy off.
- `standard`: adds owner principals, decision records/links, module policy, expired/retired hygiene, minimum component/goal/scenario counts.
- `strict`: enables all policy checks and metadata coverage. This includes evidence expiry and binding metadata, observed units, gateway approver/expiry, trust downgrades, production failure-domain coverage, accepted decision records, security coverage, thresholds, modules, lifecycle, replicas, decisions, and trade options.

Exit codes: `0` accepted, `1` rejected, `2` usage, `3` I/O, `4` JSON/decode. Errors are JSON on stderr.

## Policy, waivers, baselines

A custom policy file is a partial JSON object overlaid on `PolicyProfile.standard`:

```bash
./architecture-check show-policy --strict --output policy.json
./architecture-check validate-architecture architecture.json --as-of "$NOW" --policy policy.json
```

A waiver applies when it is unexpired at `--as-of`, its optional `rule` matches the violation rule, and its `subject` matches a violation subject. Suppressed findings appear in `waivedPolicyViolations`.

```bash
./architecture-check validate-architecture architecture.json --as-of "$NOW" --write-baseline baseline.json
./architecture-check validate-architecture architecture.json --as-of "$NOW" --baseline baseline.json
```

Baselines accept exact fingerprinted validation, policy, and goal findings. New findings fail. Kernel violations cannot be baselined.

## Trade studies

```bash
./architecture-check validate-trade study.json --as-of "$NOW" --strict
```

Trade results are relative to the listed options and evidence. Trade-study gates check trade problems plus variant and option coverage; they do not apply every architecture-layer policy to the embedded architecture.

## Runtime reconciliation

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

Reconciliation checks placements, per-component versions and digests, environment labels, duplicates, conflicts, source presence, timestamps, future timestamps, and staleness. `clean` requires the policy gate to accept and zero runtime issues. Exit `0` only when clean.

## Output

- `--format json`: deterministic envelope with schema/tool versions, input/model/policy SHA-256, profile, and `asOf`.
- `--format pretty`: terminal summary.
- `--format sarif`: SARIF 2.1.0 for architecture gates.
- `--format junit`: JUnit XML.
- `--output FILE`: write output to a file; `-` as input reads stdin.

## Report wording

State the profile, trusted time, and object being checked:

- "passes the strict policy gate on the submitted model at `asOf`"
- "aligned under provenance-valid recorded evidence"
- "no forced trade-off among the listed options"
- "reconciliation clean under supplied observations"

Do not say "verified" without naming the predicate and profile. Evidence binding fields are completeness-checked, not signature-verified. Source extraction, authenticated telemetry, and unmodeled properties are outside the checker.

## Change the library

Read `architecture-lean/docs/08-extending.md`.

- No Lean `axiom`, `sorry`, `admit`, or `native_decide`.
- Every `Architecture` field has a default.
- Every module under `Architecture/` is imported from `Architecture.lean`.
- JSON-visible changes update strict validators, default templates, schemas, fixtures, tests, and docs.
- Kernel changes update consistency and independence witnesses and `scripts/AxiomAudit.lean`.

Run `python3 architecture-lean/scripts/check_schemas.py` and `cd architecture-lean && ./scripts/verify.sh`.
