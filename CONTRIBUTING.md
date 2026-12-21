# Contributing

Thanks for improving Verifiable Architecture.

## Development setup

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd architecture-lean
lake build architecture-check
./scripts/verify.sh
```

Elan install (pinned + checksum) is documented in the root [README.md](README.md). The full verification suite requires Bash and Python 3.10+; the standalone release binary does not.

## Ground rules

- **DCO sign-off required.** Add `Signed-off-by: Your Name <you@example.com>` to every commit (`git commit -s`). The CI DCO check rejects commits without sign-off.
- Do not add Lean `axiom`, `sorry`, `admit`, or `native_decide`.
- Keep kernel changes explicit: update consistency and independence witnesses and `scripts/AxiomAudit.lean` when changing kernel axioms.
- Keep structural validation in `Architecture/Semantics/Validation.lean`; keep domain rules in their matching module and wire policy through `Policy.lean`.
- Add or update `decide` examples for concrete behavior, and prove reflection/soundness/completeness when claiming it.
- If JSON-visible structures change:
  - update strict key validators and default templates in `Architecture/IO/Json.lean`;
  - update closed schemas in `architecture-lean/schema/`, including report schemas when CLI output changes;
  - add/extend fixtures under `architecture-lean/examples/`;
  - extend `scripts/check_schemas.py` assertions;
  - update `docs/06-json-cli-policy.md` and fixture tables.
- If CLI options or exit behavior change: update `CheckMain.lean`, `usage`/`commandHelp`, docs, tests, and release/action documentation.
- Keep docs concise, present-tense, and consistent with module, theorem, CLI, and schema names.
- Run `python3 scripts/check_schemas.py` and `./scripts/verify.sh` before opening a pull request.

## Pull requests

Open a PR using the template. Include:

- what changed and why;
- tests/evidence (`./scripts/verify.sh`, schema checks, new fixtures);
- doc updates;
- limitations or trust-boundary impact;
- confirmation of DCO sign-off.

Maintainers aim to review PRs within ten business days. Security fixes should follow [SECURITY.md](SECURITY.md) instead of public PRs where disclosure would be harmful.

## Documentation links

`./scripts/verify.sh` checks all relative Markdown links across published docs. If you move or rename a doc, update every reference.

## Licensing of contributions

By contributing, you agree that your contribution is provided under the repository's [LICENSE](LICENSE) (MITNC-1.0). Do not contribute code, prose, or data you cannot license under those terms.
