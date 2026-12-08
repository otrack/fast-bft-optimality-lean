# Verify the Lean formalization.
#
#   make            # = make verify
#   make deps       # fetch prebuilt Mathlib (first time only)
#   make build      # type-check the FastBFT library
#   make audit      # check every theorem rests only on Lean's standard axioms
#   make consistency  # check the satisfiability witnesses
#   make nosorry    # reject any `sorry`/`admit` in the sources
#   make verify     # all of the above

LAKE ?= lake
STD_AXIOMS_RE := propext|Classical\.choice|Quot\.sound
SOURCES := FastBFT.lean $(shell find FastBFT -name '*.lean') Audit.lean Consistency.lean

.PHONY: all verify deps build audit consistency nosorry clean

all: verify

verify: nosorry build audit consistency
	@echo "OK: Lean specification verified."

.lake/packages/mathlib/.lake/build: lake-manifest.json lakefile.toml lean-toolchain
	$(LAKE) exe cache get
	@touch $@

deps: .lake/packages/mathlib/.lake/build

build: deps
	$(LAKE) build

nosorry:
	@if grep -nwE 'sorry|admit' $(SOURCES); then \
	  echo "FAIL: found sorry/admit"; exit 1; \
	else echo "OK: no sorry/admit"; fi

# Every `#print axioms` line must list only the standard axioms (or none).
audit: build
	@$(LAKE) env lean Audit.lean > .lake/audit.log 2>&1 || { cat .lake/audit.log; exit 1; }
	@bad=$$(grep -E 'depends on axioms' .lake/audit.log \
	  | sed -E 's/.*depends on axioms: \[(.*)\]/\1/' | tr ',' '\n' | tr -d ' ' \
	  | grep -vxE '$(STD_AXIOMS_RE)' | sort -u); \
	if [ -n "$$bad" ]; then echo "FAIL: non-standard axioms used:"; echo "$$bad"; exit 1; fi
	@echo "OK: $$(grep -cE 'depends on axioms|does not depend on any axioms' .lake/audit.log) declarations audited, standard axioms only"

consistency: build
	$(LAKE) env lean Consistency.lean
	@echo "OK: consistency witnesses check"

clean:
	$(LAKE) clean
