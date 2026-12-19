SRC = lean_frontend_ebmc_language.cpp \
      lean_netlist.cpp \
      #empty line

include ../config.inc
include ../common

CLEANFILES = lean-frontend$(LIBEXT) lean_bridge_link$(OBJEXT) \
             lean_bridge$(OBJEXT) lean_bridge_stub$(OBJEXT) \
             lean_bridge_full$(OBJEXT) lean_bridge.mode

all: lean-frontend$(LIBEXT) lean-bridge

###############################################################################

lean-frontend$(LIBEXT): $(OBJ)
	$(LINKLIB)

# ebmc links lean_bridge_link$(OBJEXT), which defines the functions of
# lean_bridge.h. With LEAN_FRONTEND=1, this is lean_bridge.c together with
# the static libraries of lean/systemverilog (built with lake) and of the
# Lean runtime, linked into one relocatable object in which all other
# symbols are local, so that they cannot clash with those of ebmc (the
# Lean runtime is built with libc++, and has its own CaDiCaL). Otherwise
# it is the stub lean_bridge_stub.c.  The COMDAT groups are removed from
# the object: otherwise the linker discards a COMDAT group of ebmc (e.g.,
# an inline function of its CaDiCaL) in favor of the one of the bridge,
# whose symbol is local, and the references of ebmc are undefined.

LEAN_DIR = ../../lean/systemverilog
LAKE ?= lake
LEAN ?= lean
OBJCOPY ?= objcopy

LEAN_MODE = $(if $(LEAN_FRONTEND),lean,stub)

# remake lean_bridge_link$(OBJEXT) when LEAN_FRONTEND changes
ifneq ($(LEAN_MODE),$(shell cat lean_bridge.mode 2>/dev/null))
.PHONY: lean_bridge.mode
endif

lean_bridge.mode:
	echo $(LEAN_MODE) > $@

.PHONY: lean-bridge

ifdef LEAN_FRONTEND

# the toolchain pinned by lean/systemverilog/lean-toolchain
LEAN_PREFIX := $(shell cd $(LEAN_DIR) && $(LEAN) --print-prefix)
LEAN_BUILD = $(LEAN_DIR)/.lake/build/lib

LEAN_ARCHIVES = $(LEAN_BUILD)/libsystemverilog_EbmcBridge.a \
                $(LEAN_BUILD)/libsystemverilog_SystemVerilog.a \
                $(LEAN_PREFIX)/lib/lean/libStd.a \
                $(LEAN_PREFIX)/lib/lean/libInit.a \
                $(LEAN_PREFIX)/lib/lean/libleanrt.a \
                $(LEAN_PREFIX)/lib/lean/libcadical.a \
                $(LEAN_PREFIX)/lib/libuv.a \
                $(LEAN_PREFIX)/lib/libgmp.a \
                $(LEAN_PREFIX)/lib/libc++.a \
                $(LEAN_PREFIX)/lib/libc++abi.a

# lake decides what is to be rebuilt
lean-bridge: lean_bridge.mode
	cd $(LEAN_DIR) && $(LAKE) build EbmcBridge:static SystemVerilog:static
	$(MAKE) lean_bridge_link$(OBJEXT)

lean_bridge$(OBJEXT): CP_CFLAGS += -I $(LEAN_PREFIX)/include

lean_bridge_link$(OBJEXT): lean_bridge$(OBJEXT) $(LEAN_ARCHIVES) \
                           lean_bridge.mode
	$(LD) -r -o lean_bridge_full$(OBJEXT) lean_bridge$(OBJEXT) \
	  --start-group $(LEAN_ARCHIVES) --end-group
	$(OBJCOPY) --remove-section=.group \
	  --keep-global-symbol=ebmc_lean_available \
	  --keep-global-symbol=ebmc_lean_run lean_bridge_full$(OBJEXT) $@
	$(RM) lean_bridge_full$(OBJEXT)

else

lean-bridge: lean_bridge_link$(OBJEXT)

lean_bridge_link$(OBJEXT): lean_bridge_stub$(OBJEXT) lean_bridge.mode
	cp lean_bridge_stub$(OBJEXT) $@

endif
