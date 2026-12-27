default: test

TEST_PL = ../../lib/cbmc/regression/test.pl

# Tests tagged broken-cpp-frontend fail with the C++ front end owing to a bug
# or a missing feature, but pass with the Lean front end. Tests that fail with
# both front ends are KNOWNBUG.
CPP_FRONTEND_EXCLUDE = -X broken-cpp-frontend

test:
	@$(TEST_PL) -e -p -c ../../../src/vlsim/vlsim $(CPP_FRONTEND_EXCLUDE)

# The tests tagged broken-svsim are excluded.  They expect the wording of
# the error messages of vlsim, or the `line directives in the output of
# its --preprocess.
svsim:
	@cd ../../lean/systemverilog && lake build svsim
	@$(TEST_PL) -e -p -c ../../../lean/systemverilog/.lake/build/bin/svsim -X broken-svsim

.PHONY: svsim
