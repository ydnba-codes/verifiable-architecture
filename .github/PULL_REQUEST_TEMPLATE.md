## Summary

<!-- What changed, why, and what adoption/proof gap it closes. -->

## Verification

- [ ] `cd architecture-lean && ./scripts/verify.sh` passes
- [ ] `python3 architecture-lean/scripts/check_schemas.py` passes (if JSON/CLI/schema changed)
- [ ] New/changed tests and fixtures are included
- [ ] Docs, examples, and `CHANGELOG.md` updated where behavior changed

## Trust-boundary and compatibility notes

- [ ] No new `axiom`, `sorry`, `admit`, or `native_decide`
- [ ] Proof/reflection claims and limitations remain accurate
- [ ] JSON/CLI/schema compatibility impact is documented
- [ ] Evidence/signature claims are not overstated

## DCO

- [ ] Every commit has a `Signed-off-by:` line (`git commit -s`)
