SRC = tla_action.cpp \
      tla_config.cpp \
      tla_ebmc_language.cpp \
      tla_eval.cpp \
      tla_instance.cpp \
      tla_language.cpp \
      tla_load.cpp \
      tla_lowering.cpp \
      tla_parse_tree.cpp \
      tla_parser.cpp \
      tla_scope.cpp \
      tla_lex.yy.cpp \
      tla_values.cpp

include ../config.inc
include ../common

CLEANFILES = tlalang$(LIBEXT) tla_lex.yy.cpp

all: tlalang$(LIBEXT)

###############################################################################

tlalang$(LIBEXT): $(OBJ)
	$(LINKLIB)

tla_lex.yy.cpp: tla_scanner.l
	$(LEX) -Pyytla -o$@ tla_scanner.l
