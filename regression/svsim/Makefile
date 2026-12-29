default: test

TEST_PL = ../../lib/cbmc/regression/test.pl

SVSIM = ../../../lean/systemverilog/.lake/build/bin/svsim

test:
	@cd ../../lean/systemverilog && lake build svsim
	@$(TEST_PL) -e -p -c $(SVSIM)

.PHONY: default test
