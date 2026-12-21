# Contributing

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd architecture-lean
lake build architecture-check
./scripts/verify.sh
```

The full verification suite needs Bash and Python 3.10 or newer. The release binary does not.

## Rules

- Sign off every commit with `git commit -s`. CI checks the `Signed-off-by:` line on pull requests.
- Do not add Lean `axiom`, `sorry`, `admit`, or `native_decide`.
- Kernel changes must update consistency and independence witnesses and `scripts/AxiomAudit.lean`.
- Structural validation goes in `Architecture/Semantics/Validation.lean`. Domain rules go in their module and policy wiring goes in `Policy.lean`.
- Add `decide` tests for concrete behavior. Add a reflection or soundness theorem when claiming one.
- JSON changes must update strict validators, default templates, schemas, fixtures, `scripts/check_schemas.py`, and docs.
- CLI changes must update `usage`, `commandHelp`, tests, and docs.
- Run `python3 scripts/check_schemas.py` and `./scripts/verify.sh` before opening a PR.

## Pull requests

Describe what changed, how it was tested, and any effect on the JSON, CLI, or proof claims. Security reports go through [SECURITY.md](SECURITY.md), not public PRs.
