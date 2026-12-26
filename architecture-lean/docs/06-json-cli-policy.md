# JSON, CLI, and Policy

This page is the hands-on guide to the tool. It explains how the JSON is read, how the command line behaves, how policies and waivers work, and how runtime reconciliation fits in. The goal is that you can open a terminal, create a model, run a gate, and understand every field in the output.

## Reading JSON

The checker reads `Architecture`, `TradeStudy`, `PolicyProfile`, `RuntimeObservation`, and `BaselineFile` values from JSON. `Architecture.IO.Json` contains the parsers, the validator helpers, the default merging, and the encoders.

Parsing happens in two steps. First the parser checks every object against the expected field set. If an object contains a key that is not part of the model, parsing stops and reports the JSON Pointer path. For example, a misspelled `expires_at` inside the first assessment produces an error at `$.assessments[0].expires_at`. This prevents a typo from silently weakening a policy gate.

Second, the parser fills omitted optional fields from default templates. Top-level architecture fields with defaults can be omitted. Optional fields inside assessments, lifecycle records, waivers, gateways, observations, and component artifacts are filled by dedicated templates. Required fields inside array elements are never synthesized. If a required field such as `artifactVersion` is missing from an assessment, decoding fails.

The `--allow-unknown-fields` flag skips the unknown-key check. Library callers can use the `...With true` variants, such as `parseArchitectureJsonWith true`. Most users should leave strict checking on.

Root `Architecture` and `TradeStudy` objects can include `$schema` so editors can offer validation and completion. Examples in `examples/` include that key.

## Schemas

The schemas live under `schema/` and use JSON Schema Draft 2020-12. Every object is closed with `additionalProperties: false`.

`architecture.schema.json` describes the carrier and its nested entities. `trade-study.schema.json` describes trade studies, options, weights, scores, and variants. `policy-profile.schema.json` describes a partial or complete policy file. `baseline.schema.json` describes a fingerprint baseline. `runtime-observations.schema.json` describes the observation array.

Four more schemas describe CLI output. `architecture-report.schema.json`, `trade-report.schema.json`, and `reconcile-report.schema.json` cover the successful report envelopes. `error.schema.json` covers the error envelope written to stderr.

The schema for `Assessment` marks `expiresAt`, `observed`, `observedUnit`, `artifactDigest`, `commit`, `issuer`, and `signature` as optional. Strict policy requires expiry and the digest, commit, and issuer fields. Verified policy additionally verifies `signature` against declared `attesters`. The model also has optional `declassifiers`, `connectorProtocols`, and `attesters` arrays.

`scripts/check_schemas.py` is an independent validator. It checks the schemas, validates the example fixtures, runs the compiled CLI, and validates the reports, errors, baselines, policies, and output formats that come back. It has no third-party Python dependencies.

## The command line

The binary is called `architecture-check`. Every gate and emit command takes a file and a trusted time.

```text
architecture-check validate-architecture FILE --as-of UNIX [options]
architecture-check validate-trade FILE --as-of UNIX [options]
architecture-check reconcile-architecture FILE OBSERVATIONS --as-of UNIX [options]
architecture-check emit FILE --as-of UNIX --out-dir DIR [options]
architecture-check check-conformance SPEC_FILE EXTRACTED_FILE [options]
architecture-check check-refinement CONCRETE_FILE ABSTRACT_FILE MAP_FILE [options]
architecture-check check-migration FILE1 FILE2 [FILE3 ...] [options]
architecture-check sign-evidence FILE --key SECRET [options]
```

The package also provides `show-policy`, `init`, `explain CODE | --list`, `--help`, and `--version`. The file argument can be `-` to read from stdin. Flags can appear before or after the file.

`--as-of` is not optional for gate and reconcile commands. Its value replaces the `asOf` field inside the model before any freshness check runs. Use the runner's clock in CI, not a timestamp copied from the file. If the model is a fixture with historical timestamps, pass the matching time explicitly, such as `--as-of 100`.

The policy options are `--minimal`, `--standard`, `--strict`, `--verified`, `--profile NAME`, and `--policy FILE`. The first four choose a built-in preset. `--verified` extends strict with `requireInformationFlow`, `requireProtocolSafety`, and `requireCryptographicAttestation`. `--policy` loads a partial JSON policy overlaid on the standard profile. A custom policy cannot be combined with a preset flag because it already starts from the standard profile.

The output options are `--format` and `--output`. `--format json` is the default and produces a compact machine report with a deterministic key order. `--format pretty` prints a grouped text summary for a terminal. `--format sarif` emits SARIF 2.1.0 for `validate-architecture`, suitable for code scanning. `--format junit` emits a JUnit testsuite with one testcase and failure details. `--output FILE` writes the selected format to a file instead of stdout.

`--max-observation-age` sets the freshness bound for reconciliation, in seconds. The default is one hour. `--baseline` applies a saved baseline, and `--write-baseline` writes one from the current findings. `--allow-unknown-fields` disables unknown-key rejection.

### Exit codes and errors

The process exit code is the quick signal for scripts. `0` means the model was accepted or reconciliation was clean. `1` means the model was rejected, a policy failed, or runtime drift was found. `2` means a usage error such as a missing argument or an invalid flag. `3` means a file could not be read or written. `4` means the input was not valid JSON, contained an unknown key, or could not be decoded.

When the command fails before producing a report, it writes a JSON error to stderr and nothing to stdout:

```json
{
  "schemaVersion": "1.0.0",
  "toolVersion": "1.0.0",
  "command": "validate-architecture",
  "accepted": false,
  "error": {
    "code": "DECODE_ERROR",
    "message": "unknown field at $.assessments[0].expires_at"
  }
}
```

The `accepted` field is false in error envelopes. Reports go to stdout or `--output`. Keeping errors on stderr makes it safe to pipe the report into another tool.

### What the reports contain

Every JSON report adds envelope fields to the gate report. They include `schemaVersion`, `toolVersion`, `command`, `inputPath`, `inputSha256`, `modelSha256`, `policySha256`, `profileName`, `asOf`, `timeSource`, `accepted`, and `rawAccepted`. The three hashes are SHA-256 hex strings. `timeSource` is `"cli"` because the timestamp came from `--as-of`.

Architecture reports also include `baselineApplied`, `baselineEntries`, `baselinedFindings`, `waivedPolicyViolationCount`, and an optional `baselineWritten` path. Reconciliation reports include `observationsPath`, `observationsSha256`, and `maxObservationAge`.

The underlying `ArchitectureGateReport` contains `profile`, `architectureValid`, `kernelOk`, `aligned`, `archOk`, `validationProblems`, `diagnosticIssues`, `invalidAssessments`, `policyViolations`, `waivedPolicyViolations`, and `accepted`. A `TradeStudyGateReport` contains `profile`, `problems`, `wellFormed`, `report`, `weightedFrontier`, `weightedChosenDominatedBy`, and `accepted`. A `RuntimeReconciliationReport` contains `profile`, `architectureValid`, `gateAccepted`, `policyViolations`, `issues`, and `clean`.

### Starting and inspecting models

`init` writes a small starter architecture with `$schema` set. It passes the standard gate at `--as-of 10`, which makes it useful for testing your setup before you replace the component with your own system.

`show-policy` prints a resolved policy profile as JSON. You can use it to inspect what `--minimal`, `--standard`, or `--strict` actually enables, or as a starting point for a custom policy file.

`explain CODE` prints a short remediation note for common codes such as `selfConnector`, `unauthorizedCrossZone`, `unboundEvidence`, `coverageShortfall`, `missingPlacement`, `staleObservation`, `conflictingObservation`, `transitiveFlowViolation`, `protocolViolation`, and `unverifiedAttestation`. `explain --list` prints every supported code (policy rules, validation kinds, kernel axioms, diagnostics, runtime issues, trade-study problems, conformance/refinement/migration issues, and CLI errors) one per line and exits `0`.

## Runtime reconciliation

Runtime observations are a JSON array. Each observation has a required `component`, `unit`, and `artifactVersion`. It can also provide `environment`, `collectedAt`, `source`, and `digest`.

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

A model can declare expected versions and digests for components through `componentArtifacts`. If a component has no entry there, its expected version falls back to the model's `modelVersion`.

`runtimeIssuesFor A now maxAge requireProvenance observations` compares the observations with the model. It reports unknown components, unknown units, unplaced component/unit pairs, version mismatches, digest mismatches, environment mismatches, duplicate observations, conflicting observations, missing placements, missing components, missing observation sources, missing observation timestamps, future timestamps, and stale observations.

A repeated component/unit pair is a duplicate. It becomes a conflict when the repeated entries disagree about version or digest. A declared placement with no matching observation is a missing placement. A component with no placements and no observation is a missing component. When provenance checking is on, observations need a source and a collection timestamp, and the age against `now` must stay within `maxAge`.

`runtimeReconciliationReportWith P now maxAge requireProvenance A observations` includes the selected policy gate in the result. `clean` means `gateAccepted && issues.isEmpty`. A structurally valid model with an unverified goal or an unwaived policy violation is not clean. The CLI passes trusted `--as-of` as `now`, uses `--max-observation-age`, and enables provenance checking.

## Validation

`ValidationProblem` has four shapes: `kernelAxiom`, `duplicateEntity`, `danglingReference`, and `invalidConstraint`. `architectureValidationProblems` collects kernel violations and adds structural checks across the optional layers: duplicate principals, modules, layers, module assignments, port contracts, environments, environment units, failure domains, unit domains, replica policies, trust zones, component zones, store classifications, component clearances, zone gateways, thresholds, evidence sources, assessment references, decision records, decision links, lifecycle records, migrations, and waivers. It also reports invalid evidence provenance and constraint failures such as a separation requirement pairing a component with itself.

`architectureValid A` is true exactly when that list is empty. `checkArchitecture` returns either the problem list or a `CheckedArchitecture` wrapper carrying a proof that validation passed.

Trade studies use `tradeStudyProblems`. It wraps architecture problems and adds duplicate option IDs, unknown or duplicate satisfied goals, a chosen option that does not exist, duplicate or unknown goal weights, duplicate or unknown weighted options, unknown score goals, duplicate score goals, invalid score intervals, duplicate or unknown variants, missing variants after variants are used, invalid variant architectures, and variant satisfaction mismatches. `tradeStudyWellFormed` checks whether that list is empty, and `checkTradeStudy` returns a proof-carrying `CheckedTradeStudy`.

## Policy profiles

A `PolicyProfile` is a record of flags and minimum counts. The three presets are cumulative.

`minimal` turns off the optional owner-principal check and the expired-waiver and retired-in-use checks. It still runs the kernel, validation, and `archOk`. It is useful for a first look or for a repository that has not yet added governance metadata.

`standard` adds owner principals, decision records, decision links, module policy, expired-waiver hygiene, and retired-in-use hygiene. It also sets minimum counts of one component, one goal, and one scenario. This is the default profile.

`strict` enables the remaining policy checks. It requires connector contracts, forbids self-connectors, checks cross-owner reads, requires deployment domains and replica coverage, enables security policy, requires quantitative targets, rejects deprecated components without replacements and incomplete migrations, requires option variants for trade studies, and asks for metadata coverage. It also enables evidence expiry and evidence binding checks. The minimum counts rise to one decision and two trade options.

`verified` starts from `strict` and adds `requireInformationFlow`, `requireProtocolSafety`, and `requireCryptographicAttestation`. Information-flow control propagates taint from classified stores through components and multi-hop `sync`/`async` connectors, admitting an expired-approval-free `Declassifier` on a connector to downgrade classification. Protocol safety requires idempotent `atLeastOnce` async connectors, endpoint-reversing saga compensators, and acyclic synchronous call graphs. Attestation requires each assessment's `issuer` to resolve to a declared `Attester` with a matching `hmac-sha256` or `sha256-envelope` signature. The corresponding findings are `transitiveFlowViolation`, `protocolViolation`, and `unverifiedAttestation`.

The profile fields are all booleans except the count fields. The schema in `schema/policy-profile.schema.json` lists them with defaults. A policy file is partial; omitted fields inherit from `PolicyProfile.standard`. For example:

```json
{
  "minDecisions": 2,
  "minTradeOptions": 3,
  "requireEvidenceExpiry": true
}
```

Policy checks also use several fields that used to be descriptive metadata. Only an `.accepted` `DecisionRecord` satisfies a decision. A passing assessment must carry an observed unit that matches the scenario threshold unit. A cross-zone connector needs a `ZoneGateway` with `approved = true`, a declared principal as `approver`, and `expiresAt >= A.asOf`, and a connector that lowers trust is rejected even with approval. A production environment must have at least one unit assigned to a failure domain. A waiver only applies when it is unexpired, its optional `rule` matches, and its `subject` matches the violation.

`rawPolicyViolations` computes the full list. `policyViolations` removes violations matched by an active waiver. `waivedPolicyViolations` keeps the suppressed findings so an audit can still see them.

## Waivers

A waiver is meant to be temporary and visible. It has an `id`, `subject`, `owner`, `reason`, `expiresAt`, and optional `rule`.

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

When the gate runs at trusted time `100`, this waiver can suppress an `evidenceWithoutExpiry` violation for subject `checkout-latency`. At time `201`, it is expired and no longer suppresses anything. A different rule or subject does not match. The report shows the raw finding was waived and increments the waived count, which makes it harder to hide debt silently.

## Baselines

A baseline lets a legacy repository adopt the gate without fixing every existing finding on day one. It stores SHA-256 fingerprints of current validation, policy, and goal findings. `--write-baseline FILE` writes those fingerprints and evaluates the model as if they were already accepted. `--baseline FILE` loads a saved baseline and accepts only the exact recorded findings. A new finding still fails the gate.

Kernel violations remain blocking even with a baseline. The baseline is a CLI feature that stores fingerprints of findings; it is not a kernel rule. That keeps the Lean gate semantics small and puts the adoption workflow in the tool where it can be inspected and tested.

## Verification, generation, evolution, and signing commands

`emit FILE --as-of UNIX --out-dir DIR [--target k8s|sql|typescript|rust|openapi|tests|all]` compiles only a gate-accepted architecture downward. It emits Kubernetes `NetworkPolicy` and `Deployment` manifests (with `topologySpreadConstraints` and `podAntiAffinity`), SQL single-writer RBAC DDL, TypeScript/Rust port scaffolds, OpenAPI 3.1 stubs, and fitness-harness specs. `--policy`/`--minimal`/`--standard`/`--strict`/`--verified` choose the acceptance gate.

`check-conformance SPEC_FILE EXTRACTED_FILE` compares extracted code/IaC facts with a verified spec, reporting undeclared components, module dependencies, store writes/reads, ports, and contract version drift. `check-refinement CONCRETE_FILE ABSTRACT_FILE MAP_FILE` checks write-sovereignty preservation under a refinement mapping. `check-migration FILE1 FILE2 [FILE3 ...]` checks each expand-contract step for breaking port removals, breaking contract changes, and unmigrated store ownership changes.

`sign-evidence FILE --key SECRET [--algorithm hmac-sha256|sha256-envelope] [--output FILE]` writes the architecture with every assessment's `signature` set using the pure Lean HMAC-SHA256 or SHA-256 envelope implementation. To pass `--verified`, also declare matching `attesters` entries (`id`, `publicKey`, `algorithm`).

Two zero-dependency Python tools at the repository root support the workflow. `tools/extractors/extract_all.py --repo DIR --out FILE [--k8s PATH] [--openapi PATH] [--observations-out FILE] [--as-of UNIX]` extracts Python/TypeScript/Rust/Go code facts, SQL and annotations, Kubernetes YAML, and OpenAPI 3.x. `tools/synthesizer/synthesize.py --requirements FILE --out FILE [--verify-with BINARY] [--profile strict|standard|minimal] [--max-iters N] [--report-out FILE]` runs a backtracking CSP placement and gateway synthesizer with Pareto-frontier analysis and an optional CEGIS loop against `architecture-check`.

## Limits of this layer

Evidence binding fields and gateway approvers are declared metadata. Under `--verified`, the CLI verifies symmetric HMAC-SHA256 and SHA-256 envelope signatures against declared attesters, but it does not verify asymmetric Ed25519/Sigstore signatures or recompute artifact digests. Custom policy files configure existing predicates; adding a new predicate requires a Lean change. Trade-study gates check trade-study problems and variant/option coverage, not every architecture-layer policy on the embedded architecture. Source extraction lives in the optional Python tools, not in the Lean library; there are no built-in C4 or Backstage importers. JSON and CLI behavior are covered by tests, not by a general Lean round-trip proof.
