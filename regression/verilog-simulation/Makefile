default: test

TEST_PL = ../../lib/cbmc/regression/test.pl

# The simulation tests run with both simulators: vlsim (src/vlsim) and
# svsim, the simulator of the SystemVerilog front end in Lean
# (lean/systemverilog, built with "lake build").
#
# Tests that a simulator does not pass, by the reason:
# vlsim-unsupported: vlsim rejects the input or does not simulate it
# svsim-unsupported: svsim rejects the input or does not simulate it

SVSIM = ../../../lean/systemverilog/.lake/build/bin/svsim

test: test-vlsim

test-vlsim:
	@$(TEST_PL) -e -p -c ../../../src/vlsim/vlsim -X vlsim-unsupported

# requires lean/systemverilog to be built (lake build)
test-svsim:
	@$(TEST_PL) -e -p -c $(SVSIM) -X svsim-unsupported
