default: test

TEST_PL = ../../lib/cbmc/regression/test.pl

test:
	@$(TEST_PL) -e -p -c ../../../src/ebmc/ebmc -X buechi

test-buechi:
	@$(TEST_PL) -e -p -c ../../../src/ebmc/ebmc -I buechi

# with Spot's ltl2tgba instead of lean-ltl2tgba
test-buechi-spot:
	@$(TEST_PL) -e -p -c "../../../src/ebmc/ebmc --spot" -I buechi -X lean-ltl2tgba

test-bitwuzla:
	@$(TEST_PL) -e -p -c "../../../src/ebmc/ebmc --bitwuzla" -X broken-smt-backend -X buechi

test-z3:
	@$(TEST_PL) -e -p -c "../../../src/ebmc/ebmc --z3" -X broken-smt-backend -X buechi

test-aig:
	@$(TEST_PL) -e -p -c "../../../src/ebmc/ebmc --aig" -X buechi

# smv-lean takes no engine options, so those in the .desc files are dropped.
# The tests tagged broken-smv-lean are excluded.  They expect ebmc's output
# format, counterexample traces or engines that smv-lean does not have.
SMV_LEAN_IGNORED_OPTIONS = '--(bound|verbosity)\s+\d+|--(bdd|buechi|aig|smv-netlist|ic3|k-induction)'

smv-lean:
	@cd ../../lean/smv_frontend && lake build
	@$(TEST_PL) -e -p -c ../../../lean/smv_frontend/.lake/build/bin/smv-lean -X broken-smv-lean -i $(SMV_LEAN_IGNORED_OPTIONS)

.PHONY: smv-lean
