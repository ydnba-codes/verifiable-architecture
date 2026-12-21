# Roadmap

## Shipped in 1.0.0

- [x] Standalone cross-OS release binaries and checksums
- [x] GitHub Action, Dockerfile, pre-commit hook
- [x] Trusted `--as-of` time on gates and reconciliation
- [x] Strict unknown-key rejection and closed input/report schemas
- [x] Schema-versioned report/error envelopes with SHA-256 integrity metadata
- [x] Custom JSON policy overlays
- [x] Rule/subject/expiry waivers
- [x] Fingerprinted baselines for legacy findings
- [x] Policy wiring for decision status, observed units, trust downgrades, gateway approval metadata, and production failure-domain coverage
- [x] Runtime placement coverage, per-component artifact expectations, provenance, freshness, duplicates/conflicts, and policy-aware `clean`
- [x] Pinned multi-OS CI, release workflow, SBOM metadata, DCO check
- [x] Security, support, contribution, issue/PR, and changelog files

## Next priorities

### 1. Evidence and report trust

- [ ] Public-key signature verification for assessment attestations (cosign/in-toto/SLSA/DSSE) with configurable trust roots.
- [ ] Artifact digest verification against supplied artifact bytes.
- [ ] Signed report envelopes and an offline `verify-report` command.
- [ ] Release artifact signing and SLSA provenance attestations.

### 2. Team-scale governance

- [ ] Multi-file/federated architecture models with per-fragment ownership and freshness.
- [ ] Baseline ratchet commands and policy severity (`warn`/`error`) selectors.
- [ ] Model ownership declarations / CODEOWNERS integration for stale-model review.
- [ ] Portfolio metrics and dashboard output.

### 3. Source and ecosystem conformance

- [ ] Deterministic importers/exporters for Structurizr/C4, Backstage, OpenAPI, and IaC (Terraform/Kubernetes manifests).
- [ ] Source-linked references and drift diffs against changed files.
- [ ] Real-system case studies and a reproducible benchmark with seeded defects.
- [ ] ADR import/link verification with status and supersession semantics.

### 4. Proof depth

- [ ] Independent declarative `Spec` + reflection/soundness theorems for every additional layer predicate and policy violation constructor.
- [ ] Declarative semantics for `ValidationProblem`/`PolicyViolation` lists and waiver/baseline filtering.
- [ ] Machine-checked JSON encode/decode round-trip and schema correspondence (or a documented subset).
- [ ] Strengthened model-adequacy guidance and explicit checked/declared/unmodeled scope reporting.

### 5. Packaging and distribution

- [ ] Root-level Lake package layout or documented pinnable Lake dependency consumption.
- [ ] Prebuilt Homebrew/Scoop/apt-style distribution channels.
- [ ] Multi-architecture macOS/Linux release builds.
- [ ] Reproducible-build verification in CI.

## Explicit non-goals

- Adding axioms to make unmodeled properties vacuously true.
- Treating AI-suggested architecture changes as verified without Lean checking.
- Claiming runtime truth from untrusted JSON observations.
- Replacing domain-specific threat models, transaction models, or availability engineering with a structural checker.
