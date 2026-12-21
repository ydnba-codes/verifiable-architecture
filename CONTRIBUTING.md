# Contributing

Thanks for helping improve Verifiable Architecture. The project has a Lean library, a CLI, JSON schemas, a GitHub Action, and documentation. Changes usually touch more than one of those pieces, so the verification script is the quickest way to see whether everything still fits together.

## Getting set up

You need Bash, Python 3.10 or newer, and Lean through elan. The toolchain is pinned in `architecture-lean/lean-toolchain`.

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd architecture-lean
lake build architecture-check
./scripts/verify.sh
```

The released binary does not need Lean or Python. Those tools are only for development.

## How changes are reviewed

Keep kernel changes small and explicit. If you add or change a kernel axiom, update its consistency witness, its independence witness, the independence theorem, `scripts/AxiomAudit.lean`, and the two kernel docs. If you add a validation rule, put it in `Architecture/Semantics/Validation.lean`. If you add a domain rule, put it in the module that owns that domain. If the rule is optional, wire it through `Policy.lean`.

Add concrete `decide` tests for anything you change. If you claim a general theorem, state the proposition and prove the `iff` or the soundness result. If a check is only tested with examples, say that in the docs.

JSON is a public interface. When a field or report changes, update the strict key validators and default templates in `Architecture/IO/Json.lean`, the closed schemas under `schema/`, the fixtures under `examples/`, and the assertions in `scripts/check_schemas.py`. When a CLI command or flag changes, update `CheckMain.lean`, the usage text, the tests, and the docs.

Before opening a pull request, run `python3 scripts/check_schemas.py` and `./scripts/verify.sh`. Describe what changed, what you tested, and whether it affects the JSON shape, CLI behavior, or proof claims.

## Sign-off and security

Every commit needs a DCO sign-off. Use `git commit -s` so the commit message includes a `Signed-off-by:` line. Pull request CI checks this.

If you find a security problem, do not open a public issue. Follow [SECURITY.md](SECURITY.md) and report it privately through GitHub.
