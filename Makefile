# wsc-blaster — see README.md for what the numbers below mean.
#
# ⚠️ ALWAYS TIME WITH `lake build`, NEVER `lake env lean`. The latter omits
#    --load-dynlib, runs the solver interpreted and is 15-50x slower. That
#    artefact is audit finding F5.

.PHONY: usage
usage:
	@echo "usage: make <target>"
	@echo "  build       - build the WSC library (incl. WSC.ShapeBridge)"
	@echo "  clean       - lake clean"
	@echo "  check       - clean-room rebuild + the verdict census (writes build.log)"
	@echo "  census      - re-run the census over an existing build.log"
	@echo "  axioms      - the axiom-declaration census"
	@echo "  provenance  - sha256 of the four production .flat files"

.PHONY: build
build:
	lake build WSC WSC.ShapeBridge

.PHONY: clean
clean:
	lake clean

# WSC.ShapeBridge is NOT reachable from WSC.lean; naming it separately is the
# difference between checking the library and checking most of it.
.PHONY: check
check:
	rm -rf .lake/build
	lake build WSC WSC.ShapeBridge 2>&1 | tee build.log
	$(MAKE) census

.PHONY: census
census:
	@echo "--- solver verdicts (expect 110 Valid + 65 Expected Falsified) ---"
	@grep -oE '✅ [A-Za-z ]+' build.log | sed 's/ *$$//' | sort | uniq -c
	@echo "--- must all be 0: Undetermined/Falsified, then error: ---"
	@grep -cE '⚠️|❌' build.log || true
	@grep -c 'error:' build.log || true
	@echo "--- expected: 20 sorry (blaster closes by admit), 5 unused variable ---"
	@grep -c "declaration uses 'sorry'" build.log || true
	@grep -c 'unused variable' build.log || true

.PHONY: axioms
axioms:
	@echo "--- axiom declarations under WSC/ (expect 45; both forms must agree) ---"
	@grep -rnE '^axiom [A-Za-z_][A-Za-z_0-9]* *[:({]' --include='*.lean' WSC/ | wc -l
	@grep -rn  '^axiom ' --include='*.lean' WSC/ | wc -l
	@echo "--- the shaped layer must declare NONE (expect 0) ---"
	@grep -rn '^axiom ' --include='*.lean' WSC/Prep WSC/Shaped WSC/Props/Shaped | wc -l

.PHONY: provenance
provenance:
	@sha256sum WSC/flats/*.flat
	@echo "cross-check against WSC/flats/PROVENANCE.md"
