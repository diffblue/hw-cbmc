# Builds the C++ reference tools for the differential tests from the object
# files of a built hw-cbmc tree (make -C src first).
#   make -C test/cpp [HWCBMC=../../../..]

HWCBMC ?= ../../../..
SRC = $(HWCBMC)/src
CBMC = $(HWCBMC)/lib/cbmc/src
CXXFLAGS = -std=c++17 -O2 -I$(SRC) -I$(CBMC) -D'LOCAL_IREP_IDS=<hw_cbmc_irep_ids.h>'
LIBS = $(CBMC)/util/util.a $(CBMC)/big-int/big-int.a
SCANNER = $(SRC)/tlalang/tla_lex.yy.o $(SRC)/tlalang/tla_parse_tree.o \
  $(SRC)/verilog/flex_interface.o
PARSER = $(SRC)/tlalang/tla_parser.o $(SCANNER)

all: tokdump parsedump scopedump

tokdump: tokdump.cpp $(SCANNER)
	$(CXX) $(CXXFLAGS) -o $@ $^ $(LIBS)

parsedump: parsedump.cpp $(PARSER)
	$(CXX) $(CXXFLAGS) -o $@ $^ $(LIBS)

scopedump: scopedump.cpp $(SRC)/tlalang/tla_scope.o $(SRC)/tlalang/tla_load.o \
  $(PARSER)
	$(CXX) $(CXXFLAGS) -o $@ $^ $(LIBS)

clean:
	rm -f tokdump parsedump scopedump
