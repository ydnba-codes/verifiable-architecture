.PHONY: build verify demo audit clean cli schema-check extension-check release-smoke

export PATH := $(HOME)/.elan/bin:$(PATH)
CLI := ./.lake/build/bin/architecture-check

build:
	lake build
	lake build architecture-check

demo:
	lake exe architecture-demo

cli: build
	$(CLI) --help

schema-check: build
	python3 scripts/check_schemas.py

audit:
	lake env lean scripts/AxiomAudit.lean

extension-check:
	python3 scripts/check_extension.py .

verify:
	./scripts/verify.sh

release-smoke: build
	$(CLI) --version
	$(CLI) validate-architecture examples/verified_architecture.json --strict --as-of 100 --format pretty

clean:
	lake clean
