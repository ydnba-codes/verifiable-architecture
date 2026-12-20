.PHONY: build verify demo audit clean cli extension-check

export PATH := $(HOME)/.elan/bin:$(PATH)

build:
	lake build

demo:
	lake exe architecture-demo

cli:
	lake exe architecture-check

audit:
	lake env lean scripts/AxiomAudit.lean

extension-check:
	python3 scripts/check_extension.py .

verify:
	./scripts/verify.sh

clean:
	lake clean
