Compiling
=========

1. You need a C/C++ compiler, Flex and Bison, and GNU make.
   The GNU Make needs to be version 3.81 or higher.
   On Debian-like distributions, including Ubuntu, do as root:
   ```
   apt-get install g++ gcc flex bison make git curl patch
   ```
   On Red Hat/Fedora or derivates, do as root:
   ```
   dnf install gcc gcc-c++ flex bison curl patch
   ```
   Note that you need g++ version 7.0 or newer.

   On Amazon Linux and similar distributions, do as root:
   ```
   yum install gcc72-c++ flex bison curl patch tar
   ```

2. Initialize and update the CBMC submodule:
   ```
   git submodule init; git submodule update
   ```

3. Download minisat:
   ```
   make -C lib/cbmc/src minisat2-download
   ```

4. Build EBMC:
   ```
   make -C src
   ```
   This also builds the CBMC submodule. The binary will be in src/ebmc/ebmc.

Building with the Lean front end
================================

EBMC can optionally be linked with the SystemVerilog front end written in
Lean (lean/systemverilog), which is then used with `--lean-frontend`
instead of the built-in Verilog front end. This is experimental, and
supported on Linux only.

1. Install elan, the Lean toolchain manager; the toolchain that
   lean/systemverilog/lean-toolchain pins is installed on demand:
   ```
   curl -sSfL https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none
   ```
   `lake` and `lean` must be on the PATH (`~/.elan/bin`).

2. Build EBMC with `LEAN_FRONTEND=1`:
   ```
   make -C src LEAN_FRONTEND=1
   ```
   This runs `lake build` in lean/systemverilog, and links the Lean
   libraries and the Lean runtime statically into src/ebmc/ebmc; the binary
   does not need the Lean toolchain at run time. Without `LEAN_FRONTEND=1`,
   `--lean-frontend` reports that ebmc is built without the Lean front end.

3. The tests are run with
   ```
   make -C regression/lean-frontend test
   ```

See lean/systemverilog/bridge/README.md for the design of the interface.
