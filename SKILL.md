---
name: verifiable-architecture
description: Formalize a software architecture into the Verifiable Architecture model, validate it with strict JSON and trusted time, analyze evidence and trade-offs, apply policy gates or custom policies, reconcile runtime observations, and report verified versus unverified claims honestly. Use when asked to model or verify an architecture, audit architecture evidence, check deployment/security/governance rules, compare design options, reconcile runtime drift, or extend the Lean 4 library.
---

# Verifiable Architecture Skill

Use this workflow to turn a software architecture into a finite, checkable model and run the Lean-verified checker. Treat the model and evidence as declared inputs, not proof of the running system.

## 1. Get the checker

Prefer a released standalone binary (no Lean required):

```bash
curl -fsSL https://github.com/ydnba-codes/verifiable-architecture/releases/download/v1.0.0/architecture-check-linux-x86_64 \
  -o architecture-check
chmod +x architecture-check
./architecture-check --version
```

For Lean development inside the repository: `export PATH="$HOME/.elan/bin:$PATH"`, `cd architecture-lean`, `lake build architecture-check`, `./scripts/verify.sh`.

## 2. Inventory the real system from evidence

Read the repository, manifests, IaC, API specs, tests, dashboards, ADRs, service catalogs, and deployment config. Record facts; do not invent owners, evidence, or assessments. State assumptions and unverified items explicitly.

The model can represent components, owners, ports/connectors, stores/reads/writes, deployment units/placements, component artifacts, goals/scenarios/fitness functions, assessments, decisions, principals, modules/layers/contracts, environments/failure domains/replicas, security zones/classifications/gateways, thresholds, lifecycle/waivers/migrations, and trade-study options/variants.

## 3. Create and edit JSON safely

Start from a schema-linked starter:

```bash
./architecture-check init --output architecture.json
```

- Unknown JSON keys are rejected at every nesting level. Fix typos instead of using `--allow-unknown-fields` unless forward compatibility requires it.
- Optional fields may be omitted and are defaulted; required fields in array elements are never synthesized.
- Include `"$schema"` at the root if using an editor with JSON Schema support.
- `Assessment` required fields: `scenario`, `verdict` (`pass`/`fail`/`unknown`), `source`, `artifactVersion`, `recordedAt`.
- `Assessment` optional fields: `expiresAt`, `observed`, `observedUnit`, `artifactDigest`, `commit`, `issuer`, `signature`.
- `ZoneGateway` supports optional `approver` (declared principal ID) and `expiresAt`.
- `Waiver` supports optional `rule`.
- `ComponentArtifact` has `component`, `version`, optional `digest`.
- `RuntimeObservation` has required `component`, `unit`, `artifactVersion`; optional `environment`, `collectedAt`, `source`, `digest`.

## 4. Validate with the right profile and trusted time

`--as-of` is **required** and overrides the model's `asOf`. Never use model-authored time as trusted gate time.

```bash
NOW="$(date +%s)"
./architecture-check validate-architecture architecture.json --as-of "$NOW" --standard --format pretty
./architecture-check validate-architecture architecture.json --as-of "$NOW" --strict
```

Profiles:

- `minimal`: kernel + validation + `archOk`, no owner-principal/waiver/retirement policy.
- `standard`: adds owner principals, decision records/links, module policy, expired/retired hygiene, and minimum component/goal/scenario counts.
- `strict`: enables all policy checks and metadata coverage, including evidence expiry, evidence binding (`artifactDigest`, `commit`, `issuer`), gateway approver/expiry, trust downgrades, observed units, production failure-domain coverage, security assignments, thresholds, modules, lifecycle, replica policies, decisions, and trade options.

`DecisionRecord.status` must be `accepted` for policy; proposed/rejected/superseded records do not count.

Exit codes: `0` accepted, `1` rejected, `2` usage, `3` I/O, `4` JSON/decode error. Errors are JSON envelopes on stderr.

## 5. Use custom policy, waivers, and baselines for real teams

```bash
./architecture-check show-policy --strict --output policy.json
./architecture-check validate-architecture architecture.json --as-of "$NOW" --policy custom-policy.json
```

A policy file is a partial JSON object overlaid on `PolicyProfile.standard` and validated against `schema/policy-profile.schema.json`.

A waiver only suppresses a matching violation when unexpired at trusted `--as-of`, its optional `rule` matches the violation rule, and its `subject` matches one of the violation's subjects. Suppressed findings remain visible in `waivedPolicyViolations`.

For legacy debt:

```bash
./architecture-check validate-architecture architecture.json --as-of "$NOW" --write-baseline baseline.json
./architecture-check validate-architecture architecture.json --as-of "$NOW" --baseline baseline.json
```

Baselines accept only exact fingerprinted validation/policy/goal findings. New findings fail; kernel violations cannot be baselined.

## 6. Analyze evidence and trade-offs

- Valid evidence requires a declared source, `artifactVersion == modelVersion`, `recordedAt <= asOf`, and unexpired `expiresAt` when present.
- Strict policy requires expiry and binding metadata on assessments. Binding fields and signatures are **not cryptographically verified** by the CLI; do not describe them as trusted attestations without an external verifier.
- Evidence conflicts (`pass` + `fail`) and unverified/violated goals are reported distinctly.
- Quantitative checks require every provenance-valid passing assessment to include a measured value and a matching `observedUnit` under strict policy.

Trade studies:

```bash
./architecture-check validate-trade trade-study.json --as-of "$NOW" --strict
```

Trade conclusions are relative to explored options and recorded evidence. Trade-study gates evaluate trade problems and variant/option coverage; they do not apply every architecture-layer policy to the embedded architecture.

## 7. Reconcile runtime observations

Observations are trusted caller input, not authenticated telemetry:

```bash
./architecture-check reconcile-architecture architecture.json observations.json \
  --strict --as-of "$NOW" --max-observation-age 3600
```

Reconciliation checks per-component `ComponentArtifact` versions/digests (falling back to `modelVersion`), declared placements, duplicate/conflicting observations, environment labels, observation source, collection timestamps, future timestamps, and staleness. `clean` means the selected policy gate accepted **and** no runtime issue was found. Exit `0` only when clean.

## 8. Output and CI integration

- `--format json` (default): machine report envelope with `schemaVersion`, `toolVersion`, `inputSha256`, `modelSha256`, `policySha256`, `asOf`, `timeSource`, profile, and gate fields.
- `--format pretty`: human summary.
- `--format sarif` (architecture gate only): SARIF 2.1.0 for code scanning.
- `--format junit`: JUnit XML.
- `--output FILE`: write report to a file.
- `-` as file reads stdin.
- GitHub Action: `action.yml`; pre-commit: `.pre-commit-hooks.yaml`.

## 9. Report findings faithfully

Separate:

- model defects (`validationProblems`);
- invalid or missing evidence (`invalidAssessments`, policy violations);
- policy violations and waived violations;
- design trade-offs;
- runtime drift/issues;
- external/runtime unknowns.

Never say an architecture is “verified” without naming the predicate/profile. Good wording:

- “passes the strict policy gate on the submitted model at trusted `asOf`”
- “aligned under provenance-valid recorded evidence”
- “no forced trade-off in the explored option set”
- “reconciliation clean under supplied observations”

State that evidence truth, cryptographic attestation verification, source extraction, authenticated telemetry, and unmodeled semantics are outside the Lean guarantee. Read `architecture-lean/docs/03-soundness-and-limits.md` before making strong assurance claims.

## 10. Extending the library

Read `architecture-lean/docs/08-extending.md`. Non-negotiables:

- no Lean `axiom`, `sorry`, `admit`, or `native_decide`;
- every `Architecture` field has a default;
- every `Architecture/*.lean` module is reachable from `Architecture.lean`;
- every policy/validation change updates `Policy.lean`, strict JSON validators, schemas, fixtures, docs, and tests;
- every kernel change updates consistency and independence witnesses and `scripts/AxiomAudit.lean`;
- run `python3 scripts/check_schemas.py` and `./scripts/verify.sh`.

## Files to read

- `README.md`, `architecture-lean/README.md`
- `architecture-lean/docs/01-axioms.md` through `docs/08-extending.md`
- `architecture-lean/schema/README.md`
- `architecture-lean/schema/architecture.schema.json`
- `architecture-lean/schema/trade-study.schema.json`
- `architecture-lean/schema/policy-profile.schema.json`
- `architecture-lean/examples/`
