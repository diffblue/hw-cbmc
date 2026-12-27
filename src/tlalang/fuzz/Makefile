# Builds the libFuzzer harnesses for the TLA+ front-end.
#   make -C src/tlalang/fuzz            builds fuzz_parser and fuzz_lowering
#   make -C src/tlalang/fuzz run-parser runs fuzz_parser for $(SECONDS) s
# Needs clang with libFuzzer (see doc/tla-tools.md).  The CBMC
# libraries are linked uninstrumented; coverage and sanitizers apply to
# the TLA+ sources, which are compiled here.

CXX = clang++
SECONDS ?= 1800
JOBS ?= 4
SANITIZE = -fsanitize=fuzzer,address,undefined -fno-sanitize-recover=undefined
COVERAGE ?=
CXXFLAGS = -std=c++17 -g -O1 $(SANITIZE) $(COVERAGE) \
  -I ../.. -I ../../../lib/cbmc/src \
  -D'LOCAL_IREP_IDS=<hw_cbmc_irep_ids.h>'

CBMC = ../../../lib/cbmc/src
LIBS = $(CBMC)/util/util.a $(CBMC)/big-int/big-int.a

PARSER_SRC = ../tla_lex.yy.cpp ../../verilog/flex_interface.cpp ../tla_parser.cpp ../tla_parse_tree.cpp
LOWERING_SRC = $(PARSER_SRC) ../tla_config.cpp ../tla_values.cpp \
  ../tla_eval.cpp ../tla_action.cpp ../tla_lowering.cpp ../tla_language.cpp \
  ../tla_instance.cpp ../tla_scope.cpp
LOWERING_LIBS = ../../smvlang/smvlang.a ../../temporal-logic/temporal-logic.a \
  $(CBMC)/langapi/langapi.a $(LIBS)

all: fuzz_parser fuzz_lowering

fuzz_parser: fuzz_parser.cpp $(PARSER_SRC)
	$(CXX) $(CXXFLAGS) -o $@ $^ $(LIBS)

fuzz_lowering: fuzz_lowering.cpp $(LOWERING_SRC)
	$(CXX) $(CXXFLAGS) -o $@ $^ $(LOWERING_LIBS)

# seeds for fuzz_lowering: module, NUL, configuration
seeds-lowering:
	mkdir -p seeds-lowering
	for c in $$(find ../../../regression/tla -name '*.cfg' -size -8k); do \
	  t=$${c%.cfg}.tla; [ -f "$$t" ] || t=$$(echo "$$t" | sed 's/_[a-z]*\.tla$$/.tla/'); \
	  [ -f "$$t" ] || continue; [ $$(stat -c %s "$$t") -lt 4096 ] || continue; \
	  { cat "$$t"; printf '\0'; cat "$$c"; } > seeds-lowering/$$(echo "$$c" | md5sum | cut -c1-16); \
	done

run-lowering: fuzz_lowering seeds-lowering
	mkdir -p corpus-lowering artifacts-lowering
	./fuzz_lowering -dict=tla.dict -max_total_time=$(SECONDS) -timeout=60 \
	  -rss_limit_mb=4096 -max_len=65536 -jobs=$(JOBS) -workers=$(JOBS) \
	  -artifact_prefix=artifacts-lowering/ corpus-lowering seeds-lowering

seeds:
	mkdir -p seeds
	find ../../../regression/tla -name '*.tla' -size -64k \
	  -exec sh -c 'cp "$$1" seeds/$$(echo "$$1" | md5sum | cut -c1-16).tla' _ {} \;

run-parser: fuzz_parser seeds
	mkdir -p corpus-parser artifacts-parser
	./fuzz_parser -dict=tla.dict -max_total_time=$(SECONDS) -timeout=10 \
	  -rss_limit_mb=4096 -max_len=65536 -jobs=$(JOBS) -workers=$(JOBS) \
	  -artifact_prefix=artifacts-parser/ corpus-parser seeds

clean:
	rm -f fuzz_parser fuzz_lowering *.o fuzz-*.log
	rm -rf seeds seeds-lowering corpus-parser corpus-lowering

.PHONY: all seeds seeds-lowering run-parser run-lowering clean
