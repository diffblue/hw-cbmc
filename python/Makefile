# Build of the pyebmc extension module (prototype).
#
# The extension module links the static libraries of EBMC and CBMC.
# Those have to be compiled as position-independent code, e.g.:
#
#   make -C ../src -j8 ebmc.dir CXX="g++ -fPIC"
#   make -C . PYTHON=python3 CXX="g++ -fPIC"
#
# PYTHON must be an interpreter that has pybind11 installed.

PYTHON ?= python3
CXX ?= g++

SRC_DIR = ../src
CPROVER_DIR = ../lib/cbmc/src

EXT_SUFFIX := $(shell $(PYTHON) -c 'import sysconfig; print(sysconfig.get_config_var("EXT_SUFFIX"))')
PY_INCLUDES := $(shell $(PYTHON) -m pybind11 --includes)

MODULE = pyebmc/_engine$(EXT_SUFFIX)

CXXFLAGS += -O2 -std=c++17 -fPIC -fvisibility=hidden -Wall
CXXFLAGS += -Wno-deprecated-declarations
CXXFLAGS += -D'LOCAL_IREP_IDS=<hw_cbmc_irep_ids.h>' -DHAVE_MINISAT2
CXXFLAGS += -I $(CPROVER_DIR) -I $(SRC_DIR) -I ../3p $(PY_INCLUDES)

EBMC_OBJ = $(filter-out $(SRC_DIR)/ebmc/main.o, \
  $(wildcard $(SRC_DIR)/ebmc/*.o $(SRC_DIR)/ebmc/cegar/*.o))

LIBS = \
  $(CPROVER_DIR)/util/util.a \
  $(CPROVER_DIR)/big-int/big-int.a \
  $(CPROVER_DIR)/langapi/langapi.a \
  $(CPROVER_DIR)/goto-programs/xml_expr.o \
  $(CPROVER_DIR)/solvers/solvers.a \
  $(SRC_DIR)/temporal-logic/temporal-logic.a \
  $(SRC_DIR)/trans-netlist/trans-netlist.a \
  $(SRC_DIR)/trans-word-level/trans-word-level.a \
  $(SRC_DIR)/aiger/aiger.a \
  $(SRC_DIR)/btor/btor.a \
  $(SRC_DIR)/smvlang/smvlang.a \
  $(SRC_DIR)/verilog/verilog.a \
  $(SRC_DIR)/vhdl/vhdl.a \
  $(SRC_DIR)/ic3/ic3.a \
  $(SRC_DIR)/old-ic3/libold-ic3.a \
  $(SRC_DIR)/old-ic3/minisat/build/release/lib/libminisat.a

all: $(MODULE)

src/engine.o: src/engine.cpp
	$(CXX) $(CXXFLAGS) -c -o $@ $<

$(MODULE): src/engine.o $(EBMC_OBJ) $(LIBS)
	$(CXX) -shared -o $@ src/engine.o \
	  -Wl,--start-group $(EBMC_OBJ) $(LIBS) -Wl,--end-group

.PHONY: test
test: $(MODULE)
	$(PYTHON) -m pytest -q tests

.PHONY: clean
clean:
	rm -f src/engine.o pyebmc/_engine*.so
