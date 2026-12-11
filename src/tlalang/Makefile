SRC = tla_ebmc_language.cpp \
      tla_parse_tree.cpp \
      tla_parser.cpp \
      tla_lex.yy.cpp

include ../config.inc
include ../common

CLEANFILES = tlalang$(LIBEXT) tla_lex.yy.cpp

all: tlalang$(LIBEXT)

###############################################################################

tlalang$(LIBEXT): $(OBJ)
	$(LINKLIB)

tla_lex.yy.cpp: tla_scanner.l
	$(LEX) -Pyytla -o$@ tla_scanner.l
