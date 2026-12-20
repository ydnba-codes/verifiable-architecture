# Contributing

Thanks for improving Verifiable Architecture.

## Development setup

```bash
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y
export PATH="$HOME/.elan/bin:$PATH"
cd architecture-lean
lake build
./scripts/verify.sh
```

## Ground rules

- Do not add Lean `axiom`, `sorry`, `admit`, or `native_decide`.
- Keep kernel changes explicit: update consistency and independence witnesses and `scripts/AxiomAudit.lean` when changing kernel axioms.
- Keep structural validation in `Architecture/Semantics/Validation.lean`; keep domain rules in their matching module and wire policy through `Policy.lean`.
- Add or update `decide` examples for concrete behavior, and prove reflection/soundness/completeness when claiming it.
- If JSON-visible structures change, update schemas in `architecture-lean/schema/`, fixtures in `architecture-lean/examples/`, and CLI checks in `scripts/verify.sh`.
- Keep docs concise, present-tense, and consistent with module and theorem names.
- Run `./scripts/verify.sh` before opening a pull request.

## Documentation links

`./scripts/verify.sh` checks all relative documentation links. If you move or rename a doc, update references in `README.md`, `architecture-lean/README.md`, `SKILL.md`, and the remaining docs under `architecture-lean/docs/`.
