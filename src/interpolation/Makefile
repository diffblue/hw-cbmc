SRC = cadical_itp.cpp \
      interpolation_engine.cpp \
      itp_aig.cpp \
      #empty line

include ../config.inc
include ../common

ifneq ($(CADICAL),)
  INCLUDES += -I $(CPROVER_DIR)/solvers/$(CADICAL)/src
endif

all: interpolation$(LIBEXT)

clean:
	$(RM) *.o *.d interpolation$(LIBEXT)

interpolation$(LIBEXT): $(OBJ)
	$(LINKLIB)
