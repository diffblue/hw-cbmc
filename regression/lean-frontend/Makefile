default: test

TEST_PL = ../../lib/cbmc/regression/test.pl

# requires ebmc built with LEAN_FRONTEND=1 (see COMPILING.md)
test:
	@$(TEST_PL) -e -p -c ../../../src/ebmc/ebmc

test-z3:
	@$(TEST_PL) -e -p -c "../../../src/ebmc/ebmc --z3"
