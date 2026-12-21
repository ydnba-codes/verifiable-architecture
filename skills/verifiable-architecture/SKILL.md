---
name: verifiable-architecture
description: Model, validate, gate, and reconcile a software architecture with the Verifiable Architecture Lean checker. Use for architecture JSON, evidence/waiver/policy checks, trade studies, runtime reconciliation, or library changes.
---

# Verifiable Architecture

Turn the system's architecture into JSON, check it with `architecture-check`, and report what the model and evidence establish.

## Get the checker

Run `architecture-check --version` first. If the command is missing, download the release asset for the host from `https://github.com/ydnba-codes/verifiable-architecture/releases/download/v1.0.0/` and verify it against `SHA256SUMS`.

The assets are `architecture-check-linux-x86_64`, `architecture-check-macos-arm64`, `architecture-check-macos-x86_64`, and `architecture-check-windows-x86_64.exe`. Make the file executable and confirm `architecture-check --version` prints `1.0.0`.

Inside a checkout of this repository, you can build from source instead. Run `cd architecture-lean`, put `$HOME/.elan/bin` on `PATH`, and run `lake build architecture-check`. The binary is in `.lake/build/bin/architecture-check`, or `architecture-check.exe` on Windows.

## Build the model from evidence

Read the repository, manifests, IaC, API specs, tests, dashboards, ADRs, and deployment configuration. Do not invent owners, evidence, or verdicts. Record unknowns as unknowns.

Start from the template:

```bash
./architecture-check init --output architecture.json
```

The model represents components and owners, ports and connectors, stores and data access, deployment units and placements, component artifacts, goals and scenarios, fitness functions and assessments, decisions, principals, modules, layers, contracts, environments, failure domains, replicas, security zones, classifications, gateways, thresholds, lifecycle records, waivers, migrations, and trade options.

Unknown JSON keys fail with a JSON Pointer. Required array-element fields are never filled from defaults. Use the schema when editing by hand.

Optional fields exist on several types. An assessment can include `expiresAt`, `observed`, `observedUnit`, `artifactDigest`, `commit`, `issuer`, and `signature`. A lifecycle record can include `replacedBy`. A waiver can include `rule`. A zone gateway can include `approver` and `expiresAt`. A runtime observation can include `environment`, `collectedAt`, `source`, and `digest`. A component artifact can include `digest`.

## Run the gate

`--as-of` is required and replaces the model's `asOf`. Pass the current trusted time, not a time from the model file.

```bash
NOW="$(date +%s)"
./architecture-check validate-architecture architecture.json --as-of "$NOW" --standard
./architecture-check validate-architecture architecture.json --as-of "$NOW" --strict
./architecture-check validate-architecture architecture.json --as-of "$NOW" --policy policy.json
```

The `minimal` profile runs the kernel, validation, and `archOk`. The `standard` profile adds owner principals, decision records and links, module policy, expired-waiver and retired-component hygiene, and minimum counts for components, goals, and scenarios. The `strict` profile enables every policy check. It requires accepted decision records, assessment expiry and binding metadata, observed units that match thresholds, approved gateways with a declared principal approver and expiry, no trust-zone downgrade, production failure-domain coverage, security coverage, threshold coverage, lifecycle coverage, replica coverage, module coverage, and trade-study option variants.

Exit `0` means accepted, `1` means rejected, `2` means usage error, `3` means I/O error, and `4` means JSON parse, unknown-key, or decode error. Errors are JSON on stderr.

## Handle policy, waivers, and baselines

A custom policy file is a partial JSON object overlaid on `PolicyProfile.standard`. Use `show-policy` to inspect a preset before editing it.

```bash
./architecture-check show-policy --strict --output policy.json
./architecture-check validate-architecture architecture.json --as-of "$NOW" --policy policy.json
```

A waiver suppresses a matching violation only when it is unexpired at `--as-of`, its optional `rule` matches the violation rule, and its `subject` matches a violation subject. Suppressed findings stay visible in `waivedPolicyViolations`.

For legacy repositories, write a baseline and then apply it:

```bash
./architecture-check validate-architecture architecture.json --as-of "$NOW" --write-baseline baseline.json
./architecture-check validate-architecture architecture.json --as-of "$NOW" --baseline baseline.json
```

A baseline accepts only the exact fingerprinted validation, policy, and goal findings recorded in it. New findings still fail. Kernel violations cannot be baselined.

## Check trade studies

```bash
./architecture-check validate-trade study.json --as-of "$NOW" --strict
```

Trade-study results are relative to the listed options and recorded evidence. The gate checks trade problems plus variant and option coverage. It does not apply every architecture-layer policy to the embedded architecture.

## Reconcile runtime observations

Observations are a JSON array. Each item needs `component`, `unit`, and `artifactVersion`. Optional fields are `environment`, `collectedAt`, `source`, and `digest`.

```bash
./architecture-check reconcile-architecture architecture.json observations.json \
  --strict --as-of "$NOW" --max-observation-age 3600
```

Reconciliation checks placement coverage, per-component versions and digests, environment labels, duplicate and conflicting observations, missing sources, missing timestamps, future timestamps, and stale observations. `clean` requires the policy gate to accept and the issue list to be empty. Exit `0` only when clean.

## Format the output

Use `--format json` for the deterministic report envelope. It includes the schema and tool versions, input, model, and policy SHA-256 hashes, the profile, and `asOf`. Use `--format pretty` for a terminal summary, `--format sarif` for SARIF 2.1.0 from `validate-architecture`, or `--format junit` for JUnit XML. Use `--output FILE` to write the report to a file, and use `-` as the input path to read stdin.

## Report the result accurately

Name the profile, trusted time, and object being checked. Good phrasing is "passes the strict policy gate on the submitted model at `asOf`", "aligned under provenance-valid recorded evidence", "no forced trade-off among the listed options", or "reconciliation clean under supplied observations".

Do not say an architecture is simply verified. Evidence binding fields are checked for presence and consistency, not verified cryptography. Source extraction, authenticated telemetry, and unmodeled properties stay outside the checker.

## Change the library

Read `architecture-lean/docs/08-extending.md` before changing the Lean library. Never add Lean `axiom`, `sorry`, `admit`, or `native_decide`. Every `Architecture` field must have a default, and every module under `Architecture/` must be imported from `Architecture.lean`. JSON-visible changes need strict validators, default templates, closed schemas, fixtures, tests, and docs. Kernel changes need consistency and independence witnesses and an update to `scripts/AxiomAudit.lean`.

Run `python3 architecture-lean/scripts/check_schemas.py` and `cd architecture-lean && ./scripts/verify.sh` after changing the library.
