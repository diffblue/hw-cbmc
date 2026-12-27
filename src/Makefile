DIRS = ebmc hw-cbmc fastppa temporal-logic trans-word-level trans-netlist \
       verilog vhdl smvlang tlalang old-ic3 ic3 interpolation aiger btor \
       lean-frontend vlindex vlsim

CPROVER_DIR:=../lib/cbmc/src

all: hw-cbmc.dir ebmc.dir fastppa.dir vlindex.dir vlsim.dir

.PHONY: $(patsubst %, %.dir, $(DIRS))
$(patsubst %, %.dir, $(DIRS)):
	## Entering $(basename $@)
	$(MAKE) $(MAKEARGS) -C $(basename $@)

# Dependencies

vhdl.dir: cprover.dir

ebmc.dir: trans-word-level.dir trans-netlist.dir verilog.dir vhdl.dir \
      smvlang.dir tlalang.dir aiger.dir btor.dir lean-frontend.dir \
      temporal-logic.dir interpolation.dir cprover.dir

interpolation.dir: trans-netlist.dir cprover.dir

lean-frontend.dir: cprover.dir

ifneq ($(BUILD_ENV),MSVC)
ebmc.dir: old-ic3.dir ic3.dir
endif

hw-cbmc.dir: ebmc.dir trans-word-level.dir trans-netlist.dir verilog.dir \
         vhdl.dir smvlang.dir cprover.dir temporal-logic.dir

fastppa.dir: ebmc.dir trans-word-level.dir trans-netlist.dir verilog.dir \
         smvlang.dir aiger.dir temporal-logic.dir cprover.dir

vlindex.dir: ebmc.dir cprover.dir verilog.dir

vlsim.dir: ebmc.dir trans-word-level.dir cprover.dir verilog.dir

# building cbmc proper
.PHONY: cprover.dir
cprover.dir:
	$(MAKE) $(MAKEARGS) -C $(CPROVER_DIR) \
  CP_EXTRA_CXXFLAGS='-I ../../../../src -DLOCAL_IREP_IDS=\<hw_cbmc_irep_ids.h\>' \
  cbmc.dir

.PHONY: clean
clean: $(patsubst %, %_clean, $(DIRS)) cprover_clean

.PHONY: $(patsubst %, %_clean, $(DIRS))
$(patsubst %, %_clean, $(DIRS)):
	if [ -e $(patsubst %_clean, %, $@)/. ] ; then \
	        $(MAKE) $(MAKEARGS) -C $(patsubst %_clean, %, $@) clean ; \
	fi

.PHONY: cprover_clean
cprover_clean:
	$(MAKE) $(MAKEARGS) -C $(CPROVER_DIR) clean
