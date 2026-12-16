default: test

TEST_PL = ../../lib/cbmc/regression/test.pl

test:
	@$(TEST_PL) -e -p -c ../../../src/ebmc/ebmc

test-bitwuzla:
	@$(TEST_PL) -e -p -c "../../../src/ebmc/ebmc --bitwuzla" -X broken-smt-backend

test-z3:
	@$(TEST_PL) -e -p -c "../../../src/ebmc/ebmc --z3" -X broken-smt-backend
