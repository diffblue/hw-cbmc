default: test

TEST_PL = ../../lib/cbmc/regression/test.pl

# Tests tagged broken-cpp-frontend fail with the C++ front end owing to a bug
# or a missing feature, but pass with the Lean front end. Tests that fail with
# both front ends are KNOWNBUG.
CPP_FRONTEND_EXCLUDE = -X broken-cpp-frontend

test:
	@$(TEST_PL) -e -p -c ../../../src/vlsim/vlsim $(CPP_FRONTEND_EXCLUDE)
