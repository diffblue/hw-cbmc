# External tools for testing the TLA+ front-end

None of these is needed to build ebmc or to run `make -C regression/tla
test`.  They are used by the cross-checks and the fuzzers.

## TLC

TLC is in `tla2tools.jar`, which `regression/tla/corpus/fetch.sh`
downloads to `regression/tla/corpus/standard/`.  It needs Java 11 or
later.  `scripts/tlc-run.sh spec.tla [spec.cfg]` runs TLC with one worker
and prints `PROVED`, `REFUTED <what>` or `ERROR <reason>`.  Set
`TLA2TOOLS` to use another jar.

## Apalache

    curl -sL -o apalache.tgz \
      https://github.com/apalache-mc/apalache/releases/latest/download/apalache.tgz
    tar xzf apalache.tgz
    ./apalache/bin/apalache-mc version     # 0.63.0 was tested

Apalache needs type annotations for most corpus specs and only does
bounded checking; it is not used as an oracle by the scripts.

## NuSMV

The NuSMV 2.7.1 binary release needs glibc 2.38.  On older systems use
2.6.0:

    curl -sL -o nusmv.tgz \
      https://nusmv.fbk.eu/distrib/NuSMV-2.6.0-linux64.tar.gz
    tar xzf nusmv.tgz

The scripts use `$NUSMV`, then `~/bin/NuSMV`, then `NuSMV` on the PATH.

## Spot

`ltl2tgba` from Spot (https://spot.lre.epita.fr/) is used by the liveness
cross-check and by `ebmc --buechi`, which runs `ltl2tgba` from the PATH.
On this development host the Spot libraries are in `~/bin`, so set
`LD_LIBRARY_PATH=$HOME/bin` (otherwise ltl2tgba fails with "libspot.so.0:
cannot open shared object file").  The scripts use `$LTL2TGBA`, then
`~/bin/ltl2tgba`.

## libFuzzer

libFuzzer is part of clang (tested with clang 15).  No installation is
needed beyond clang with its compiler-rt runtime; check with

    echo 'extern "C" int LLVMFuzzerTestOneInput(const unsigned char *,
      unsigned long) { return 0; }' > t.cpp
    clang++ -fsanitize=fuzzer,address,undefined t.cpp

On Debian/Ubuntu install `clang` and `libclang-rt-dev` (or
`libfuzzer-<version>-dev`); on Amazon Linux and Fedora, `clang` and
`compiler-rt`.  See `src/tlalang/fuzz/README.md` for the harnesses.
