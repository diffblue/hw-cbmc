# pyebmc: prototype of the Python bindings

This directory is a prototype of the design in
[`doc/pyebmc-design.md`](../doc/pyebmc-design.md). It implements the core
flow of the design (read, elaborate, check, report, trace) on top of the
EBMC engines, and it lists in "Findings" what the implementation showed
about the design.

```python
import pyebmc

with pyebmc.Design() as design:
    design.read_verilog("examples/designs/counter.sv", systemverilog=True)
    design.set_top("counter")
    design.elaborate()

    result = design.check_property(bound=20)
    for prop in result.properties:
        print(prop.name, prop.status.value)
        if prop.refuted:
            design.get_trace(prop).write_vcd(f"{prop.name}.vcd")
```

## Layout

| Path | Contents |
|-|-|
| `src/engine.cpp` | pybind11 module `pyebmc._engine`: session, properties, traces, `cprover.Expr` and `cprover.Type` |
| `pyebmc/` | `Design`, `Property`, `ProveResult`, `Trace`, `Module`, the enums and the exceptions |
| `pycprover/` | `Expr`, `Type`, `SourceLocation` and their subclasses |
| `tests/` | pytest suite, and `differential.py`, the comparison with the `ebmc` command line |
| `examples/` | the usage examples of the design as scripts, with their expected output |

## Building and testing

The extension module links the static EBMC and CBMC libraries, which must
be built as position-independent code. The build is a Makefile in this
directory. A build system for wheels (scikit-build-core or meson-python)
is not part of the prototype.

```shell
# once: pybind11 and pytest in a virtual environment
python3 -m venv venv && venv/bin/pip install pybind11 pytest mypy

# EBMC and CBMC as position-independent code
make -C ../lib/cbmc/src minisat2-download
make -C ../src -j8 ebmc.dir CXX="g++ -fPIC" CC="gcc -fPIC"

# the module
make -C . PYTHON=$PWD/venv/bin/python CXX="g++ -fPIC"

# tests, examples, type check
PYTHONPATH=. venv/bin/python -m pytest tests
venv/bin/python examples/run_examples.py
PYTHONPATH=. venv/bin/python -m mypy --strict pyebmc pycprover

# comparison with the command line, over the regression suites
venv/bin/python tests/differential.py
```

## What is implemented

- `Design`: constructor options, `close()` and the context manager,
  `read_verilog`, `read_verilog_string`, `read_smv`, `read_smv_string`,
  `set_top`, `elaborate`, `set_reset` (one cycle), `check_property`
  (engines `BMC`, `K_INDUCTION`, `IC3`, `BDD`; `buechi`; solver per
  session or per call), `add_property`, `add_constraint`,
  `get_property`, `set_property_role`, `disable_property`,
  `enable_property`, `get_trace`, `random_traces`, `report_properties`,
  `report_modules`, and the queries `modules`, `properties`, `inputs`,
  `state_variables`.
- Enums instead of strings. A string where an enum is expected raises
  `TypeError`.
- The exception hierarchy. Source errors carry `file`, `line` and
  `message`. `read_*` parses the file at once and raises `ParseError`.
- The messages of the engine go to `logging.getLogger("pyebmc")`.
- The GIL is released during every engine call. One process-wide lock
  serialises the engine calls of all designs and threads.
- `pycprover.Expr` and `pycprover.Type` with subclasses, traversal,
  structural equality and hashing. `pyebmc.cprover` re-exports them.

## What is not implemented

These raise `NotImplementedError`.

| Item | Why |
|-|-|
| `Engine.K_INDUCTION_STEP` | EBMC has no option for the step case alone. `k_induction.cpp` runs base and step together. |
| `check_property(timeout=...)`, `KeyboardInterrupt` during a check | The solvers have no interrupt. See Findings. |
| `add_constraint(..., step=n)` | A constraint for one time frame has no representation in the transition system. |
| `set_reset(cycles=n)` for n > 1, `set_reset_sequence` | `--reset` constrains the first time frame only. |

The Verilog standard (`systemverilog=True`), the defines and the include
directories are options of the whole EBMC command line. Per-call values of
`read_verilog` therefore apply to all files of the design.

## Findings for the design

The design document says these things differently from what the
prototype could do. Each item is a candidate for the next revision.

1. **Default verbosity.** The constructor has `verbosity=2`, and the text
   says status messages are logged at `INFO`. CBMC level 2 is "warnings",
   so with the default no status message exists. The prototype defaults
   to 6, the level of the `ebmc` binary. Levels up to 1 map to `ERROR`, 2 to
   `WARNING`, 3 to 6 to `INFO`, and higher levels to `DEBUG`.
2. **Constants.** `ConstantExpr.value` is the value as CBMC stores it,
   which is hexadecimal for bit-vectors (`'A'` for 10), not binary.
   `as_int()` takes care of this.
3. **Interrupting a check.** No solver of EBMC has `interrupt()` in the
   interface that `ebmc_solver_factory` returns, and the IC3, BDD and
   k-induction engines have no cancellation point. Timeouts and
   `KeyboardInterrupt` need an interface change in the engines, as the
   design already says for the CaDiCaL interface. Running the engine in a
   child process would be an alternative that works without it.
4. **Invariant failures abort the process.** CBMC is built without
   `CPROVER_INVARIANT_DO_NOT_ABORT`, so an invariant violation in an
   engine ends the Python interpreter. The design does not say what
   `check_property` does for it. An abort-to-exception mode of CBMC, or a
   child process per check, would make this an `EbmcError`.
5. **Reference counts.** CBMC's `irept` uses non-atomic reference counts.
   `Expr`, `Type` and `Property` objects hold `irept`s, so creating,
   copying or deleting them in one thread while the engine runs in
   another is a data race, even though the objects are immutable. The
   design's single lock covers the engine calls only. The prototype does
   not lock the accessors. A real implementation has to take the engine
   lock in them, or to convert the trees to plain Python data when a
   `Property` is created.
6. **Source locations in expressions.** Locations in `Expr` objects of
   designs that were read from a string name the temporary file that the
   binding wrote. Errors and `Module.file` use the `filename` given by the
   caller.
7. **Trace length.** `Trace.steps` counts time frames, the same number
   that `--bound` takes plus one. `random_traces(steps=n)` gives `n + 1`
   time frames. The design should say so.
8. **Traces from IC3.** `Engine.IC3` refutes properties without a trace,
   so `has_trace` is false for them, which the text of `has_trace`
   does not say. BMC, k-induction and BDD give traces.
9. **Properties added by `add_constraint`.** A constraint is an
   assumption property of the design, so it appears in
   `Design.properties` with role `ASSUME`, named `<top>.constraintN`.
10. **Random seed.** `random_traces` always used the seed 0. The
    prototype adds a `random_seed` parameter to the callback overload in
    `src/ebmc/random_traces.h`. Without `seed`, each call uses
    `std::random_device`.
11. **Module list.** The symbol table has a module `$root`, the root of
    the elaborated hierarchy. `Design.modules` omits it.
12. **SMV expressions.** `Property.expression` falls back to CBMC's
    generic dump for some SMV expressions, because the SMV expression
    printer does not handle all types.
