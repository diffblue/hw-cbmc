default: test

TEST_PL = ../../lib/cbmc/regression/test.pl

# svsynth: the test runs svsynth, the synthesis of the SystemVerilog front
# end in Lean (lean/systemverilog, built with "lake build"), not ebmc
SVSYNTH = ../../../lean/systemverilog/.lake/build/bin/svsynth

# Tests tagged broken-cpp-frontend fail with the C++ front end owing to a bug
# or a missing feature, but pass with the Lean front end. Tests that fail with
# both front ends are KNOWNBUG.
CPP_FRONTEND_EXCLUDE = -X broken-cpp-frontend -X svsynth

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

# Tests that fail with the Lean front end, by the reason:
# lean-frontend-option: uses an option that the Lean front end does not
#   support, or one whose output is specific to the C++ front end
#   (--show-parse, --show-symbol-table, ...)
# lean-frontend-assert-syntax: uses ebmc's 'assert name: expression' syntax
# lean-frontend-error-message: the input is rejected, but with a different
#   error message or exit code
# lean-frontend-accepts: the Lean front end accepts an input that the test
#   expects to be rejected
# lean-frontend-unsupported: the Lean front end rejects the input, or does not
#   synthesize all of the design or all of the properties
# lean-frontend-x-z: different verdict owing to x/z values (the Lean front end
#   synthesizes two-valued logic)
# lean-frontend-verdict: different verdict
# lean-frontend-output: same verdicts, but different property names,
#   expression printing, traces or log messages
LEAN_FRONTEND_EXCLUDE = \
	-X lean-frontend-option \
	-X lean-frontend-assert-syntax \
	-X lean-frontend-error-message \
	-X lean-frontend-accepts \
	-X lean-frontend-unsupported \
	-X lean-frontend-x-z \
	-X lean-frontend-verdict \
	-X lean-frontend-output

# requires ebmc built with LEAN_FRONTEND=1 (see COMPILING.md)
test-lean-frontend:
	@$(TEST_PL) -e -p -c "../../../src/ebmc/ebmc --lean-frontend" -X buechi -X svsynth $(LEAN_FRONTEND_EXCLUDE)

# requires lean/systemverilog to be built (lake build)
test-svsynth:
	@$(TEST_PL) -e -p -c $(SVSYNTH) -I svsynth
