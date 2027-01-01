
CXXFLAGS = -Wno-write-strings -D __STDC_LIMIT_MACROS -D __STDC_FORMAT_MACROS -O3 $(INC_DIR)

CXFLAGS = $(INC_DIR)
CFLAGS =   -O3  $(INC_DIR) 
CXX = g++
CC = gcc
ARCH_FLAG =

PROG_NAME = ic3

vpath %.cc seq_circ
vpath %.hh seq_circ
vpath %.cc build_prob
vpath %.hh build_prob

# ../common derives the object files and the dependency files (.d) from
# SRC, and includes the latter; hence, SRC is set before ../common.
BUILD_PROB = g3en_cnf.cc g0en_cnf.cc g1en_cnf.cc \
             g2en_cnf.cc assign_indexes.cc build_arrays.cc

SEQ_CIRC = p1rint_blif.cc p2rint_blif.cc finish_gate.cc \
           a2dd_gate.cc a3dd_gate.cc c2irc_util.cc \
           circuit.cc a4dd_spec_buffs.cc a5dd_spec_buffs.cc \
           l0ast_touch.cc l1ast_touch.cc

SRC_ROOT = m5y_aiger_print.cc m4y_aiger_print.cc r7ead_input.cc \
           r6ead_input.cc g2ate_ord.cc i4nit_sat_solvers.cc \
           l1ift_states.cc r5ead_input.cc r4ead_input.cc \
           c4oi.cc c5tg.cc c2tg.cc \
           r3ead_input.cc r2ead_input.cc r1ead_input.cc \
           r0ead_input.cc dnf_io.cc m1ain.cc var_map.cc \
           p1arameters.cc i3nit_sat_solvers.cc interface.cc \
           u3til.cc s3tat.cc p5ick_lit.cc \
           p0ick_lit.cc find_red_cls.cc u2til.cc \
           e5xclude_state.cc p3ush_clauses_forward.cc i2nit_sat_solvers.cc \
           l0ift_states.cc u1til.cc s2horten_clause.cc \
           u0til.cc e4xclude_state.cc s1tat.cc \
           e3xclude_state.cc v1erify.cc o1utput.cc \
           v0erify.cc p2ush_clauses_forward.cc e2xclude_state.cc \
           e1xclude_state.cc c1onv_vars.cc c0ex.cc \
           i1nit.cc next_time_frame.cc hash_table.cc \
           my_printf.cc

SRC = $(SRC_ROOT) $(BUILD_PROB) $(SEQ_CIRC)

include ../config.inc
include ../common

MINISAT_INC = minisat

INC_DIR = -I . -I build_prob -I seq_circ -I $(MINISAT_INC) -I $(CPROVER_DIR) -I ..

CLEANFILES = $(PROG_NAME)

LINK_OPTIONS =

LIB_PATH = 	minisat/build/release/lib


all : libold-ic3$(LIBEXT) make_minisat

libold-ic3$(LIBEXT): $(OBJ)
	$(LINKLIB)

make_minisat: 
	cd minisat; make lr

clean : clean_ic3 clean_minisat

clean_ic3:
	rm -f $(OBJ_DIR)/*.o $(OBJ_DIR)/*.d ic3 aic3 libold-ic3$(LIBEXT) *~

clean_minisat:
	cd minisat; make clean

debug   :
	make "CXXFLAGS=-g $(CXFLAGS)" all
prof : 
	make  "CXXFLAGS=$(CXFLAGS) -pg" "LINK_OPTIONS=$(LINK_OPTIONS) -pg" all
prof1: 
	make  "CXXFLAGS=$(CXXFLAGS) -pg -g" "LINK_OPTIONS=$(LINK_OPTIONS) -pg"
opt: 
	make  "CXXFLAGS=$(CXXFLAGS) -O3" 
static:
	make  "CXXFLAGS=$(CXXFLAGS) -O3 -static" "LINK_OPTIONS= -static"

