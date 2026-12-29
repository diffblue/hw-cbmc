default: test

TEST_PL = ../../lib/cbmc/regression/test.pl

# Tests tagged broken-cpp-frontend fail with the C++ front end owing to a bug
# or a missing feature, but pass with the Lean front end. Tests that fail with
# both front ends are KNOWNBUG.
CPP_FRONTEND_EXCLUDE = -X broken-cpp-frontend

test:
	@$(TEST_PL) -e -p -c ../../../src/ebmc/ebmc -X buechi $(CPP_FRONTEND_EXCLUDE)

test-buechi:
	@$(TEST_PL) -e -p -c ../../../src/ebmc/ebmc -I buechi $(CPP_FRONTEND_EXCLUDE)

test-bitwuzla:
	@$(TEST_PL) -e -p -c "../../../src/ebmc/ebmc --bitwuzla" -X broken-smt-backend -X buechi $(CPP_FRONTEND_EXCLUDE)

test-z3:
	@$(TEST_PL) -e -p -c "../../../src/ebmc/ebmc --z3" -X broken-smt-backend -X buechi $(CPP_FRONTEND_EXCLUDE)

test-aig:
	@$(TEST_PL) -e -p -c "../../../src/ebmc/ebmc --aig" -X buechi $(CPP_FRONTEND_EXCLUDE)
