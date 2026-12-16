# pyebmc — Python Bindings for EBMC

## Design Document (RFC)

**Status:** Request for Comments  
**Date:** 2026-05-10  
**Revised:** 2026-12-12, following the review of #1848

### Goals

1. Provide a Pythonic API for EBMC that feels natural to EDA engineers
   accustomed to Tcl-based tool scripting (Cadence, Synopsys, Mentor).
2. Follow standard Python conventions (PEP 8, context managers, iterators,
   properties, exceptions).
3. Mirror the EDA Tcl idiom of imperative "command" calls that configure and
   query a persistent session/database, while wrapping them in proper Python
   objects.

### Design Principles

| EDA Tcl Convention | pyebmc Python Equivalent |
|-|-|
| Global tool database / session | `pyebmc.Design` object (explicit session) |
| `read_verilog`, `read_hdl` commands | `design.read_verilog(...)` methods |
| `set_top`, `elaborate` | `design.set_top(...)`, `design.elaborate()` |
| `check_property`, `prove` | `design.check_property(...)` |
| `report_*` commands | `design.report_properties()`, iteration |
| `-option value` flags | Keyword arguments |
| Return status codes | Exceptions + result enums |
| `get_*` / `set_*` attribute queries | Python `@property` accessors |

---

## Package Structure

```
pyebmc/
├── __init__.py          # Public API re-exports (Design, Property, etc.)
├── design.py            # Design class (the session object)
├── property.py          # Property / PropertyResult data classes
├── trace.py             # Trace / Waveform access
├── module.py            # Module introspection
├── exceptions.py        # Exception hierarchy
├── cprover.py           # Re-exports pycprover (second import path)
├── _engine.py           # Low-level C++ binding (pybind11)
└── py.typed             # PEP 561 marker

pycprover/               # CBMC-derived IR types (separate top-level package)
├── __init__.py          # Re-exports Expr, Type, SourceLocation
├── expr.py              # Expr class and subclass registry
├── type.py              # Type class and subclass registry
└── py.typed             # PEP 561 marker
```

The `pycprover` package contains types originating from the CBMC
intermediate representation (`exprt`, `typet`, `source_locationt`). These
are general-purpose IR nodes not specific to EBMC. The `pyebmc` package
contains EBMC-specific objects (`Design`, `Property`, `Trace`, etc.).

`pycprover` is the import path to use:

```python
from pycprover import Expr, Type, SourceLocation
```

`pycprover` is meant to become a standalone distribution that other
CBMC-based tools can share. Until then, the `pyebmc` wheel ships both
top-level packages, and `pyebmc.cprover` re-exports `pycprover`, so both
paths give the same classes from the first release on. When `pycprover`
gets its own distribution, `pyebmc` will depend on it and stop bundling
it. No user import has to change at that point.

---

## Core API

### Session: `Design`

The central object, analogous to a Tcl tool session. All state lives here.

```python
import pyebmc

# Create a session (like opening a tool shell)
design = pyebmc.Design()

# --- Reading sources (like read_verilog / read_file) ---
design.read_verilog("alu.sv")
design.read_verilog("top.sv", systemverilog=True)
design.read_smv("model.smv")

# --- Elaboration (like elaborate / set_top) ---
design.set_top("top")
design.elaborate()

# --- Accessing the design hierarchy ---
for mod in design.modules:
    print(mod.name, mod.file, mod.line)

# --- Properties ---
for prop in design.properties:
    print(prop.name, prop.expression, prop.status)
```

#### Constructor

```python
class Design:
    def __init__(
        self,
        *,
        verbosity: int = 2,
        solver: Solver = Solver.MINISAT,
        defines: dict[str, str] | None = None,
        include_dirs: list[str | Path] | None = None,
    ) -> None: ...

    def close(self) -> None:
        """Release the design and everything the engine holds for it.
        Calling close() a second time does nothing. Any other method
        raises EbmcError once the design is closed."""
        ...

    def __enter__(self) -> "Design": ...

    def __exit__(self, exc_type, exc_value, traceback) -> None:
        """Calls close()."""
        ...
```

`solver` takes a member of the `Solver` enum (see
[Enums](#engine-solver-reportformat-propertyrole-enums)). `defines` and
`include_dirs` are session-wide defaults for every later `read_verilog`
call, like the Tcl `set_define` and `set_include_path` commands.

A `Design` is a context manager:

```python
with pyebmc.Design() as design:
    design.read_verilog("top.sv", systemverilog=True)
    ...
# the design is closed here
```

`Property`, `Trace` and `Expr` objects that were returned earlier are
self-contained values and stay valid after `close()`. Without an explicit
`close()`, the engine state is released when the `Design` object is
garbage-collected.

Several `Design` objects can be alive in one process. See
[Runtime Behavior](#runtime-behavior) for what this means for threads.

#### Source Reading Commands

These mirror the Tcl `read_*` family. Include directories and defines
that apply to the whole design are given once, to the `Design`
constructor. The keyword arguments of `read_verilog` add to them for one
file: per-call `defines` are merged over the session defines (the
per-call value wins), and per-call `include_dirs` are searched before the
session directories.

```python
def read_verilog(
    self,
    path: str | Path,
    *,
    systemverilog: bool = False,
    defines: dict[str, str] | None = None,
    include_dirs: list[str | Path] | None = None,
) -> None: ...

def read_verilog_string(
    self,
    source: str,
    *,
    systemverilog: bool = False,
    filename: str = "<string>",
    defines: dict[str, str] | None = None,
) -> None:
    """Read Verilog/SystemVerilog source from a Python string."""
    ...

def read_smv(self, path: str | Path) -> None: ...

def read_smv_string(
    self,
    source: str,
    *,
    filename: str = "<string>",
) -> None:
    """Read an SMV model from a Python string."""
    ...
```

#### Elaboration Commands

```python
def set_top(self, module_name: str) -> None: ...

def elaborate(self) -> None:
    """Elaborate the design. Raises ElaborationError on failure."""
    ...

def set_reset(
    self,
    signal: str,
    *,
    active_high: bool = True,
    cycles: int = 1,
) -> None:
    """Define a reset by one signal: `signal` is active for the first
    `cycles` clock cycles and inactive afterwards.
    Mirrors the Tcl set_reset_sequence idiom. `cycles=1` corresponds
    to the EBMC option --reset."""
    ...

def set_reset_sequence(
    self,
    stimulus: "Sequence[Mapping[str, int]] | Trace",
) -> None:
    """Define a reset by per-cycle stimulus, for designs that need a
    coordinated input sequence over many cycles. stimulus[i] maps
    input names to their values in clock cycle i. An input that a
    cycle does not mention is unconstrained in that cycle. A Trace is
    accepted as well; its values for the inputs of the design are
    used."""
    ...
```

Only one reset definition is active: a later call to `set_reset` or
`set_reset_sequence` replaces the earlier one. The stimulus is ordinary
Python data, so a script can load it from whatever file format the reset
sequence is kept in.

A third form is planned, in which a synthesizable SystemVerilog module
drives the inputs during the reset phase and is detached afterwards. It
will be a separate method (`set_reset_driver`, see
[Future Extensions](#future-extensions)), so adding it does not change the
two methods above.

#### Verification Commands

The core "prove" / "check" commands, matching the EDA idiom of running
analysis on the current design state:

```python
def check_property(
    self,
    *,
    bound: int = 10,
    property: "str | Property | None" = None,  # default: all enabled properties
    engine: Engine = Engine.BMC,
    solver: Solver | None = None,              # override session solver
    buechi: bool = False,
    timeout: float | None = None,              # seconds
) -> "ProveResult": ...
```

`engine` and `solver` take enum members (see
[Enums](#engine-solver-reportformat-propertyrole-enums)). Strings are not
accepted, so a misspelled name is caught by the editor and the type
checker, and nothing falls back to a default.

With `buechi=True`, the properties are translated to Büchi acceptance
conditions before the engine runs. This is the EBMC option `--buechi`,
which is a translation step and not an engine of its own.

If `timeout` expires, the check stops and the result has `timed_out` set.
Properties whose check was not finished keep the status `UNKNOWN`.

#### Referring to Properties

Every method with a `property` argument accepts a `Property` object or a
string. A string is compared with `Property.name` first and with
`Property.identifier` second. If nothing matches, the method raises
`PropertyNotFoundError`.

#### Constraints

```python
def add_constraint(
    self,
    expression: str,
    *,
    step: int | None = None,
) -> None:
    """Add a constraint to the verification.
    If step is given, the constraint applies only at that time frame.
    Otherwise it applies at all time frames.

    `expression` is a Boolean expression over the signals of the
    design, without temporal operators; see "Expression Strings".
    Raises ParseError or TypecheckError."""
    ...
```

#### Expression Strings

`add_constraint` and `add_property` parse their `expression` argument the
same way: with the expression parser of the source language of the top
module. This is the parser behind the EBMC options `-p` and `--reset`.

- For a Verilog or SystemVerilog design, the string is a Verilog
  expression. Signals are named hierarchically, starting with the top
  module: `counter.cnt == 3`, not `cnt == 3`.
- For an SMV design, the string is an SMV expression. EBMC does not
  implement this yet (`-p` reports "not yet implemented" for an SMV
  model), so both methods raise `EbmcError` for SMV designs until it
  does.

`add_constraint` requires a state predicate. `add_property` takes the
same kind of expression and requires it to hold in every state: it adds
an implicit `always`, as `-p` does. SVA temporal operators and sequences
are not accepted in these strings yet; see
[Open Questions](#open-questions).

#### Property Management

```python
def add_property(
    self,
    name: str,
    expression: str,
) -> None:
    """Add an assertion from an expression string. The expression has
    to hold in every state; see "Expression Strings"."""
    ...

def get_property(self, name: str) -> "Property":
    """Look up one property by name or identifier.
    Raises PropertyNotFoundError."""
    ...

def set_property_role(
    self,
    property: "str | Property",
    role: PropertyRole,
) -> None:
    """Turn an assertion into an assumption (PropertyRole.ASSUME) or an
    assumption into an assertion (PropertyRole.ASSERT)."""
    ...

def disable_property(self, property: "str | Property") -> None:
    """Disable a property so it is excluded from verification."""
    ...

def enable_property(self, property: "str | Property") -> None:
    """Re-enable a previously disabled property."""
    ...
```

`set_property_role` is the building block for compositional
(assume-guarantee) flows and for sharing properties between formal and
simulation-based verification. The first release converts between
`ASSERT` and `ASSUME`. Converting a cover property, or converting a
property into a cover property, raises `ValueError`.

A role change invalidates earlier results: an assumption that becomes an
assertion no longer supports the proofs that relied on it.
`set_property_role` therefore sets the status of the changed property to
`ASSUMED` or `UNKNOWN`, and resets the status of every other checked
property to `UNKNOWN`. The results from before the change remain
available in the `ProveResult` objects that were returned earlier.

Adding properties and constraints from `Expr` trees
(`add_property_expr`, `add_constraint_expr`) is deferred together with
expression construction; see
[Constructing expressions](#constructing-expressions-deferred-to-v2).

#### Trace / Waveform Access

```python
def get_trace(self, property: "str | Property") -> "Trace | None":
    """Get the trace of a property, if one is available: the
    counterexample of a refuted assertion, or the witness of a cover
    property that was reached. Returns None if the property has no
    trace. Property.has_trace tells in advance."""
    ...

def random_traces(
    self,
    *,
    count: int = 1,
    steps: int = 10,
    seed: int | None = None,
) -> list["Trace"]: ...
```

There is no `Design.write_vcd`. Writing a waveform is
`design.get_trace(prop).write_vcd(path)`. All trace handling is on
`Trace`, and a property without a trace shows up in the caller as the
`None` that `get_trace` returns.

#### Reporting Commands

```python
def report_properties(
    self,
    *,
    format: ReportFormat = ReportFormat.TEXT,
) -> str:
    """Return formatted property report."""
    ...

def report_modules(
    self,
    *,
    format: ReportFormat = ReportFormat.TEXT,
) -> str: ...
```

#### State Query Properties

```python
@property
def modules(self) -> list["Module"]: ...

@property
def properties(self) -> list["Property"]: ...

@property
def state_variables(self) -> list[str]: ...

@property
def inputs(self) -> list[str]: ...
```

`Property` objects are snapshots: they hold the status at the time they
were obtained. Read `design.properties` or call `design.get_property(...)`
again after a check or a role change.

---

### Data Classes

#### `Module`

```python
@dataclass(frozen=True)
class Module:
    name: str
    identifier: str
    mode: str              # "Verilog", "SMV", etc.
    file: str | None
    line: int | None
```

#### `Property`

```python
from pycprover import Expr

@dataclass
class Property:
    name: str              # e.g. "top.p1"
    identifier: str        # e.g. "Verilog::$root.top.p1"
    role: PropertyRole     # ASSERT, ASSUME or COVER
    expr: Expr             # structured expression tree (see pycprover.Expr)
    expression: str        # the property in source-language syntax
    status: PropertyStatus
    bound: int | None
    failure_reason: str | None
    proof_method: str | None

    @property
    def proved(self) -> bool:
        """The status is PROVED or PROVED_UP_TO_BOUND."""
        ...

    @property
    def refuted(self) -> bool:
        """The status is REFUTED."""
        ...

    @property
    def has_trace(self) -> bool:
        """Design.get_trace returns a trace for this property: the
        counterexample of a refuted assertion, or the witness of a
        cover property that was reached."""
        ...
```

`name` is the hierarchical name that EBMC prints and that the option
`--property` takes, e.g. `top.p1`. This is the handle for users.
`identifier` is the identifier of the property in EBMC's symbol table,
e.g. `Verilog::$root.top.p1`. It appears in EBMC's JSON output and is
useful when matching against that. Methods accept either one, or the
`Property` object itself; see
[Referring to Properties](#referring-to-properties).

`expression` is the text EBMC prints for the property, in the syntax of
the source language. It is produced with the symbol table of the design.
`str(prop.expr)` needs no design and uses CBMC's generic expression
syntax instead.

#### `PropertyStatus` (Enum)

```python
class PropertyStatus(enum.Enum):
    UNKNOWN = "unknown"
    PROVED = "proved"
    PROVED_UP_TO_BOUND = "proved_up_to_bound"
    REFUTED = "refuted"
    REFUTED_UP_TO_BOUND = "refuted_up_to_bound"
    DISABLED = "disabled"
    ASSUMED = "assumed"
    UNSUPPORTED = "unsupported"
    INCONCLUSIVE = "inconclusive"
    FAILURE = "failure"
    DROPPED = "dropped"
```

| Status | Meaning |
|-|-|
| `UNKNOWN` | Not checked yet, or the check was interrupted or timed out. |
| `PROVED` | An assertion holds on all executions, without a bound (e.g. IC3, BDD, k-induction). A cover property was reached; a trace is available. |
| `PROVED_UP_TO_BOUND` | No counterexample exists within `Property.bound` cycles (BMC). This is not a proof of the property. |
| `REFUTED` | A counterexample exists; a trace is available if `has_trace` is set. |
| `REFUTED_UP_TO_BOUND` | A cover property was not reached within `Property.bound` cycles. |
| `DISABLED` | Excluded by `disable_property`. |
| `ASSUMED` | The property is an assumption. It is not checked and it constrains the checks of the other properties. |
| `UNSUPPORTED` | The engine cannot handle this kind of property; `failure_reason` says why. Another engine may be able to. |
| `INCONCLUSIVE` | The engine ran to completion but could not decide, e.g. the step case of k-induction failed. A larger bound or another engine may decide it. |
| `FAILURE` | The analysis did not complete because of an error, e.g. in the solver; see `failure_reason`. Some engines also report a property that they do not support this way. |
| `DROPPED` | The engine gave up on the property. No engine produces this status at present. |

The names follow EBMC's output, which prints `PROVED up to bound 20` for
the bounded result. They differ from EBMC's internal C++ enum in the two
bounded members, which are called `..._WITH_BOUND` there.

#### `Engine`, `Solver`, `ReportFormat`, `PropertyRole` (Enums)

```python
class Engine(enum.Enum):
    BMC = "bmc"                            # bounded model checking
    K_INDUCTION = "k-induction"            # base case and step case, k = bound
    K_INDUCTION_STEP = "k-induction-step"  # step case only
    IC3 = "ic3"                            # unbounded, bit-level
    BDD = "bdd"                            # unbounded, BDD-based

class Solver(enum.Enum):
    # SAT solvers, linked into pyebmc
    MINISAT = "minisat"
    CADICAL = "cadical"
    # SMT solvers, run as separate executables found on the PATH
    Z3 = "z3"
    BITWUZLA = "bitwuzla"
    BOOLECTOR = "boolector"
    CVC5 = "cvc5"
    MATHSAT = "mathsat"
    YICES = "yices"

class ReportFormat(enum.Enum):
    TEXT = "text"
    JSON = "json"
    XML = "xml"

class PropertyRole(enum.Enum):
    ASSERT = "assert"
    ASSUME = "assume"
    COVER = "cover"
```

Parameters of these types take enum members only. Passing a string,
such as `engine="ic3"`, raises `TypeError`.

#### `ProveResult`

```python
@dataclass(frozen=True)
class ProveResult:
    properties: list[Property]
    timed_out: bool = False

    @property
    def all_proved(self) -> bool:
        """Every checked property is proved (Property.proved).
        Assumptions and disabled properties are not counted."""
        ...

    @property
    def has_counterexample(self) -> bool:
        """Some assertion is refuted."""
        ...

    def __bool__(self) -> bool:
        """True if all properties proved (enables `if design.check_property(): ...`)."""
        return self.all_proved
```

#### `Trace`

```python
@dataclass(frozen=True)
class Trace:
    steps: int
    signals: list[str]

    def value(self, signal: str, step: int) -> str:
        """Get signal value at a given time step."""
        ...

    def values(self, signal: str) -> list[str]:
        """Get all values of a signal across time."""
        ...

    def to_vcd(self) -> str:
        """Render trace as VCD string."""
        ...

    def write_vcd(self, path: str | Path) -> None:
        """Write the trace as a VCD waveform file."""
        ...

    def to_dict(self) -> dict[str, list[str]]:
        """Signal name -> list of values per step."""
        ...
```

---

### Exceptions

```python
class EbmcError(Exception):
    """Base exception for all pyebmc errors."""

class EbmcSourceError(EbmcError):
    """Base class of the errors that point at a place in a source
    file or in an expression string."""
    file: str | None
    line: int | None
    message: str

class ParseError(EbmcSourceError):
    """Raised on a syntax error, by read_* and for expression strings."""

class ElaborationError(EbmcSourceError):
    """Raised when elaborate() fails."""

class TypecheckError(EbmcSourceError):
    """Raised on a type error, e.g. an unknown identifier in an
    expression string."""

class SolverError(EbmcError):
    """Raised when the solver encounters an error."""

class PropertyNotFoundError(EbmcError, KeyError):
    """Raised when referencing a non-existent property."""
```

All errors that originate in source code carry `file`, `line` and
`message`. A tool that wants to show source locations, such as an IDE
wrapper or a test reporter, catches `EbmcSourceError`.

EBMC's Verilog front end interleaves elaboration and type checking, and
it reports the errors of both through one C++ error type. The binding
cannot tell them apart until the front end tags them. In the first
release, `elaborate()` therefore raises `ElaborationError` for both kinds,
with the source location. `TypecheckError` is raised for the expression
strings given to `add_property` and `add_constraint`.

---

## Usage Examples

### Example 1: Basic BMC (mirrors Tcl `read_verilog` / `check_property` flow)

```python
import pyebmc

with pyebmc.Design(solver=pyebmc.Solver.CADICAL) as design:
    design.read_verilog("top.sv", systemverilog=True)
    design.set_top("top")
    design.elaborate()

    result = design.check_property(bound=20)

    if result:
        print("All properties proved within bound 20")
    else:
        for prop in result.properties:
            if prop.refuted:
                print(f"FAIL: {prop.name} — {prop.failure_reason}")
                design.get_trace(prop).write_vcd(f"{prop.name}.vcd")
```

### Example 2: Unbounded verification with IC3

```python
design = pyebmc.Design()
design.read_verilog("counter.sv", systemverilog=True)
design.set_top("counter")
design.elaborate()

result = design.check_property(engine=pyebmc.Engine.IC3)
assert result.all_proved
```

### Example 3: K-induction with 5 time frames

```python
design = pyebmc.Design()
design.read_verilog("arbiter.sv", systemverilog=True)
design.set_top("arbiter")
design.elaborate()

# Base case: check no counterexample exists within 5 steps
base = design.check_property(bound=5, engine=pyebmc.Engine.BMC)
if not base:
    print("Counterexample found in base case")
else:
    # Step case: check the inductive step at k=5
    step = design.check_property(
        bound=5, engine=pyebmc.Engine.K_INDUCTION_STEP)
    if step:
        print("Property proved by induction with k=5")
    else:
        print("Induction step failed — try increasing bound")
```

### Example 4: BMC with a custom constraint

```python
design = pyebmc.Design()
design.read_verilog_string("""
module counter(input clk);
  reg [3:0] cnt;
  initial cnt = 0;
  always @(posedge clk) cnt <= cnt + 1;
  p1: assert property (@(posedge clk) cnt <= 10);
endmodule
""", systemverilog=True)
design.set_top("counter")
design.elaborate()

# Constrain cnt to increment from 0 to 10 across time frames
for step in range(11):
    design.add_constraint(f"counter.cnt == {step}", step=step)

result = design.check_property(bound=10)
if result:
    print("Property holds under the constrained counter sequence")
```

### Example 5: Iterative deepening (common EDA scripting pattern)

```python
design = pyebmc.Design()
design.read_verilog("fifo.sv", systemverilog=True)
design.set_top("fifo")
design.elaborate()

for bound in [5, 10, 20, 50]:
    result = design.check_property(bound=bound, engine=pyebmc.Engine.BMC)
    if not result.has_counterexample:
        print(f"No bugs found up to bound {bound}")
    else:
        break
```

### Example 6: Random trace generation (test stimulus)

```python
design = pyebmc.Design()
design.read_verilog("dut.sv", systemverilog=True)
design.set_top("dut")
design.elaborate()

traces = design.random_traces(count=100, steps=50, seed=42)
for i, trace in enumerate(traces):
    with open(f"trace_{i}.vcd", "w") as f:
        f.write(trace.to_vcd())
```

### Example 7: Design introspection (like Tcl `get_ports`, `get_cells`)

```python
design = pyebmc.Design()
design.read_verilog("chip.sv", systemverilog=True)
design.set_top("chip")
design.elaborate()

print("Modules:", [m.name for m in design.modules])
print("Inputs:", design.inputs)
print("State variables:", design.state_variables)

# Iterate properties with expression access
for prop in design.properties:
    print(f"{prop.name}: {prop.expression}")
    print(f"  expr id: {prop.expr.id}, type: {prop.expr.type}")
    for op in prop.expr:
        print(f"    operand: {op.id}")
```

### Example 8: Cover properties and assume-guarantee

```python
from pyebmc import Design, Engine, PropertyRole

with Design() as design:
    design.read_verilog("cache.sv", systemverilog=True)
    design.set_top("cache")
    design.elaborate()

    # Cover properties show how far a bounded check gets into the design
    result = design.check_property(bound=30)
    for prop in result.properties:
        if prop.role is PropertyRole.COVER:
            if prop.has_trace:
                design.get_trace(prop).write_vcd(f"{prop.name}.cover.vcd")
            else:
                print(f"{prop.name} not reached within bound {prop.bound}")

    # Prove a lemma, then use it as an assumption for the main property
    lemma = design.get_property("cache.lru_onehot")
    if design.check_property(property=lemma, engine=Engine.IC3):
        design.set_property_role(lemma, PropertyRole.ASSUME)
        design.check_property(property="cache.no_stale_read", bound=30)
```

---

## Expr and Type Bindings (`pycprover`)

This section describes the Python bindings for CBMC's `exprt` and `typet`
intermediate representation, exposed in the `pycprover` package.
These are general-purpose IR types originating from the CBMC framework — not
EBMC-specific — and are therefore separated into their own package.

The bindings expose them as immutable, tree-structured Python objects that
support iteration, pattern matching, and pretty-printing.

### Design Rationale

CBMC's IR is a tree of `irept` nodes. Each node has:
- An **id** (a string tag identifying the node kind, e.g. `"and"`, `"symbol"`, `"constant"`)
- **Named sub-nodes** (key-value attributes, e.g. `ID_type`, `ID_identifier`)
- **Unnamed sub-nodes** (ordered children / operands)

The Python bindings mirror this structure faithfully, allowing users to
traverse and inspect property expressions programmatically — essential for
EDA scripting workflows that filter, transform, or report on assertions.

Placing these in `pycprover` keeps the namespace clean: EBMC-specific
objects (`Design`, `Property`, `Trace`) live in `pyebmc`, while the
underlying IR types are accessed via:

```python
from pycprover import Expr, Type, SourceLocation
```

`pyebmc.cprover` is a second import path for the same classes; see
[Package Structure](#package-structure).

### Package Location

```
pycprover/
├── __init__.py      # Re-exports Expr, Type, SourceLocation
├── expr.py          # Expr class, subclasses, and registry
└── type.py          # Type class and subclasses
```

---

### `pycprover.Expr` — Expression Tree Node

```python
# pycprover/expr.py

class Expr:
    """Immutable expression node. Wraps CBMC's exprt."""

    @property
    def id(self) -> str:
        """Node kind identifier (e.g. 'and', 'not', 'symbol', 'constant',
        'sva_always', 'G', 'U', etc.)."""
        ...

    @property
    def type(self) -> "Type":
        """The type of this expression."""
        ...

    @property
    def operands(self) -> tuple["Expr", ...]:
        """Ordered child expressions (immutable tuple)."""
        ...

    # --- Iteration (enables `for op in expr`) ---

    def __iter__(self) -> Iterator["Expr"]:
        """Iterate over direct operands."""
        return iter(self.operands)

    def __len__(self) -> int:
        """Number of direct operands."""
        return len(self.operands)

    def __getitem__(self, index: int) -> "Expr":
        """Access operand by index."""
        return self.operands[index]

    # --- Named attribute access ---

    def get(self, key: str) -> str | None:
        """Get a string-valued named attribute (named_sub) by key, e.g.
        'identifier' of a symbol or 'value' of a constant.
        Returns None if not present.

        This mirrors irept::get, which returns the id of the named
        sub. For an attribute that holds a tree, that is the id of its
        root node only. Use the typed accessors (type, source_location,
        ArrayType.size, ...) to get such attributes as objects."""
        ...

    def __contains__(self, key: str) -> bool:
        """Check if a named attribute exists."""
        ...

    # --- Pretty-printing ---

    def __str__(self) -> str:
        """Human-readable rendering in CBMC's generic expression
        syntax. Rendering in Verilog/SVA syntax needs the symbol table
        of a design; Property.expression has that text."""
        ...

    def __repr__(self) -> str:
        """Debug representation showing the IR structure."""
        ...

    # --- Structural equality and hashing ---

    def __eq__(self, other: object) -> bool: ...
    def __hash__(self) -> int: ...

    # --- Tree traversal ---

    def depth_first(self) -> Iterator["Expr"]:
        """Pre-order depth-first traversal of the entire expression tree."""
        yield self
        for op in self.operands:
            yield from op.depth_first()

    def find(self, expr_id: str) -> Iterator["Expr"]:
        """Yield all sub-expressions with the given id."""
        for node in self.depth_first():
            if node.id == expr_id:
                yield node

    # --- Convenience predicates ---

    @property
    def is_constant(self) -> bool:
        return self.id == "constant"

    @property
    def is_symbol(self) -> bool:
        return self.id == "symbol"

    @property
    def is_boolean(self) -> bool:
        return self.type.id == "bool"

    # --- Source location ---

    @property
    def source_location(self) -> "SourceLocation | None":
        """Source file/line where this expression was defined, if available."""
        ...
```

#### Symbol-specific accessors

```python
class SymbolExpr(Expr):
    """Specialization for symbol expressions (id == 'symbol')."""

    @property
    def identifier(self) -> str:
        """The full symbol identifier (e.g. 'main.cnt1')."""
        ...

    @property
    def display_name(self) -> str:
        """Short display name."""
        ...
```

#### Constant-specific accessors

```python
class ConstantExpr(Expr):
    """Specialization for constant expressions (id == 'constant')."""

    @property
    def value(self) -> str:
        """The constant value as a string (binary for bitvectors)."""
        ...

    def as_int(self) -> int:
        """Interpret the constant as a Python integer."""
        ...
```

#### Temporal / SVA expression accessors

```python
class SvaAlwaysExpr(Expr):
    """SVA 'always' property (id == 'sva_always')."""

    @property
    def property(self) -> Expr:
        """The sub-property under 'always'."""
        return self.operands[0]


class SvaEventuallyExpr(Expr):
    """SVA 's_eventually' / 'eventually' (id == 'sva_s_eventually')."""

    @property
    def property(self) -> Expr:
        return self.operands[0]


class GExpr(Expr):
    """LTL 'G' (globally) operator."""

    @property
    def property(self) -> Expr:
        return self.operands[0]


class FExpr(Expr):
    """LTL 'F' (finally/eventually) operator."""

    @property
    def property(self) -> Expr:
        return self.operands[0]


class UExpr(Expr):
    """LTL 'U' (until) operator."""

    @property
    def left(self) -> Expr:
        return self.operands[0]

    @property
    def right(self) -> Expr:
        return self.operands[1]
```

---

### `pycprover.Type` — Type Node

```python
# pycprover/type.py

class Type:
    """Immutable type node. Wraps CBMC's typet."""

    @property
    def id(self) -> str:
        """Type kind identifier (e.g. 'bool', 'unsignedbv', 'signedbv',
        'array', 'struct')."""
        ...

    @property
    def subtypes(self) -> tuple["Type", ...]:
        """Sub-types (e.g. element type of an array)."""
        ...

    # --- Named attribute access ---

    def get(self, key: str) -> str | None:
        """Get a named attribute by key (e.g. 'width' for bitvectors)."""
        ...

    # --- Convenience accessors ---

    @property
    def width(self) -> int | None:
        """Bit width for bitvector types. None for non-bitvector types."""
        w = self.get("width")
        return int(w) if w is not None else None

    @property
    def is_bool(self) -> bool:
        return self.id == "bool"

    @property
    def is_signed(self) -> bool:
        return self.id == "signedbv"

    @property
    def is_unsigned(self) -> bool:
        return self.id == "unsignedbv"

    # --- Pretty-printing ---

    def __str__(self) -> str:
        """Human-readable type string (e.g. 'bit[7:0]', 'bool')."""
        ...

    def __repr__(self) -> str: ...
    def __eq__(self, other: object) -> bool: ...
    def __hash__(self) -> int: ...
```

#### Bitvector type specialization

```python
class UnsignedBvType(Type):
    """Unsigned bitvector type (id == 'unsignedbv')."""

    @property
    def width(self) -> int: ...


class SignedBvType(Type):
    """Signed bitvector type (id == 'signedbv')."""

    @property
    def width(self) -> int: ...


class ArrayType(Type):
    """Array type (id == 'array')."""

    @property
    def element_type(self) -> Type: ...

    @property
    def size(self) -> Expr:
        """Array size expression."""
        ...
```

---

### `pycprover.SourceLocation`

```python
# pycprover/expr.py (co-located with Expr)

@dataclass(frozen=True)
class SourceLocation:
    file: str | None
    line: int | None
    column: int | None
    function: str | None
```

---

### Property Iteration with Expression Access

The `Property.expr` field exposes the full `pycprover.Expr` tree, enabling
programmatic inspection:

```python
import pyebmc

design = pyebmc.Design()
design.read_verilog("top.sv", systemverilog=True)
design.set_top("top")
design.elaborate()

for prop in design.properties:
    print(f"{prop.name}: {prop.expr}")          # pretty-printed
    print(f"  kind: {prop.expr.id}")            # e.g. "sva_always"
    print(f"  type: {prop.expr.type}")          # e.g. "bool"

    # Walk the expression tree
    for sub in prop.expr.depth_first():
        if sub.is_symbol:
            print(f"  references signal: {sub.identifier}")

    # Pattern: find all 'eventually' sub-properties
    for ev in prop.expr.find("sva_s_eventually"):
        print(f"  has liveness sub-property: {ev.property}")
```

### Filtering properties by expression structure

```python
# Find all properties that reference a specific signal
def properties_referencing(design, signal_name):
    for prop in design.properties:
        symbols = [s for s in prop.expr.find("symbol")]
        if any(signal_name in s.identifier for s in symbols):
            yield prop

# Find all liveness properties
liveness = [p for p in design.properties
            if p.expr.id in ("sva_s_eventually", "sva_eventually", "F")]
```

### Constructing expressions (deferred to v2)

The first release offers read-only expression inspection. Building
expressions in Python is deferred to a second version, together with the
two `Design` methods that consume such expressions,
`add_property_expr(name, expression: Expr)` and
`add_constraint_expr(expression: Expr, *, step=None)`. Until then,
properties and constraints are added as strings.

The intended direction is that expression construction mirrors the tree
structure:

```python
from pycprover import symbol, constant, G
from pycprover import unsigned_bv

# Build: G(counter != 0)
counter = symbol("main.counter", type=unsigned_bv(8))
zero = constant(0, type=unsigned_bv(8))
prop_expr = G(counter != zero)

design.add_property_expr("my_prop", prop_expr)
```

This sketch does not fix the API. The second version has to settle, among
other things:

- the signatures of the constructor functions (`symbol`, `constant`, the
  temporal operators) and of the type constructors;
- which Python operators `Expr` overloads. `Expr.__eq__` is structural
  equality today and is needed for hashing, so `==` cannot also build an
  equality expression;
- how operand widths and signedness are matched in `counter != zero`:
  Verilog's promotion rules, or a strict rule that rejects operands of
  different types;
- whether symbols are free-standing, as above, or looked up in a `Design`
  so that their type comes from the design.

---

### Implementation Notes for Expr/Type Bindings

The pybind11 layer wraps `exprt` and `typet` in a `cprover` submodule:

```cpp
// In _engine.cpp (pybind11 module). An illustration of the approach,
// not the final binding code. Type is bound the same way.
auto cprover = m.def_submodule("cprover", "CBMC IR types");

py::class_<exprt>(cprover, "Expr")
    .def_property_readonly("id", [](const exprt &e) {
        return id2string(e.id());
    })
    .def_property_readonly("type", [](const exprt &e) {
        return e.type();
    })
    .def_property_readonly("operands", [](const exprt &e) {
        return py::tuple(py::cast(e.operands()));
    })
    // as irept::get: the id of the named sub
    .def("get", [](const exprt &e, const std::string &key) -> py::object {
        const irept &sub = e.find(irep_idt{key});
        if(sub.is_nil()) return py::none();
        return py::str(id2string(sub.id()));
    })
    .def("__str__", [](const exprt &e) {
        return format_to_string(e);
    })
    .def("__repr__", [](const exprt &e) {
        return "<cprover.Expr id='" + id2string(e.id()) + "' operands=" +
               std::to_string(e.operands().size()) + ">";
    })
    .def("__eq__", [](const exprt &a, const exprt &b) { return a == b; })
    .def("__hash__", [](const exprt &e) { return e.hash(); });
```

The Python-side `pycprover/expr.py` module adds the subclass dispatch,
convenience methods, and iteration protocol on top of the raw pybind11
wrapper. A registry maps `id` strings to Python subclasses:

```python
# pycprover/expr.py

_EXPR_REGISTRY: dict[str, type[Expr]] = {
    "symbol": SymbolExpr,
    "constant": ConstantExpr,
    "sva_always": SvaAlwaysExpr,
    "sva_s_eventually": SvaEventuallyExpr,
    "G": GExpr,
    "F": FExpr,
    "U": UExpr,
}

def _wrap_expr(raw: _engine.cprover.Expr) -> Expr:
    """Wrap a raw C++ Expr into the appropriate Python subclass."""
    cls = _EXPR_REGISTRY.get(raw.id, Expr)
    obj = cls.__new__(cls)
    obj._raw = raw
    return obj
```

---

## Implementation Strategy

### Binding Layer

Use **pybind11** to wrap the C++ EBMC internals. The `_engine` module
exposes a thin C++ class that holds:

- A `cmdlinet` (populated from Python keyword args)
- A `transition_systemt` (after elaboration)
- An `ebmc_propertiest` (after property extraction)
- A `message_handlert` (routing messages to Python logging)

The Python `Design` class wraps `_engine.Session` and translates between
Pythonic types and the C++ IR.

### Build System

- Use `scikit-build-core` or `meson-python` for the build.
- Link against the existing EBMC/CBMC static libraries.
- Distribute as a wheel; see
  [Python Versions, Distribution and Licensing](#python-versions-distribution-and-licensing).

### Message Handling

EBMC messages route to Python's `logging` module:

```python
import logging
logging.getLogger("pyebmc").setLevel(logging.WARNING)
```

This replaces the Tcl pattern of `set_verbose` / `suppress_message`.

The status messages of the engines (which property is being checked, the
current bound of an incremental check) are logged at `INFO` level. They
are the progress indication of the first release; there is no progress
callback yet.

### Runtime Behavior

**GIL.** The binding releases the GIL in every call that parses,
elaborates or solves (`read_*`, `elaborate`, `check_property`,
`random_traces`). It takes the GIL again only to hand a message to
`logging`. Other Python threads keep running during a long check.

**Threads and multiple designs.** Any number of `Design` objects can
exist in one process, but engine calls do not run in parallel. CBMC and
the EBMC front ends keep process-wide state without locking: the string
table behind `irep_idt`, and the parser objects `verilog_parser_ptr` and
`smv_parser_ptr`. `pyebmc` therefore holds one process-wide lock during
each engine call. Calls from several threads are safe, and they run one
after the other. To run checks in parallel, use one process per check
(`multiprocessing`, `concurrent.futures.ProcessPoolExecutor`). Each
process reads its own design; a `Design` cannot be pickled.

**Ctrl-C.** A `KeyboardInterrupt` is raised from the running call when
it was made from the main thread. The engine runs in a worker thread
while the calling thread waits and checks for signals. On SIGINT the
binding asks the solver to stop and raises once the engine has returned.
CBMC's MiniSat interface has `interrupt()` for this; the CaDiCaL
interface and the external SMT solver process need the equivalent. The
`Design` stays usable afterwards. Properties whose check was finished
keep their result, the others have the status `UNKNOWN`.

**Timeouts.** `check_property(timeout=...)` stops the engine in the same
way and returns a `ProveResult` with `timed_out` set.

**Cleanup.** `Design.close()` and the context manager release the engine
state at a defined point; see [Constructor](#constructor).

### Python Versions, Distribution and Licensing

- **Python version.** `pyebmc` supports Python 3.10 and later. The API
  uses PEP 604 unions such as `str | Path`.
- **Wheels.** Binary wheels are built for the platforms on which EBMC's
  CI builds and tests EBMC today: Linux x86_64 (manylinux), macOS arm64
  and Windows x86_64. Other platforms install from the source
  distribution, which needs a C++17 compiler, Flex and Bison.
- **Solvers.** The wheel links MiniSat and CaDiCaL statically, as the
  EBMC binary does. The SMT solvers (Z3, Bitwuzla, Boolector, CVC5,
  MathSAT, Yices) are not part of the wheel: EBMC runs them as separate
  executables, so the user installs the solver and makes it available on
  the `PATH`. Selecting an SMT solver that is not installed raises
  `SolverError`.
- **Licenses.** EBMC is under a 3-clause BSD license, CBMC under a
  4-clause BSD license, MiniSat and CaDiCaL under the MIT license, and
  pybind11 under a 3-clause BSD license. `pyebmc` is released under
  EBMC's license, and the wheel contains the license texts of the
  components it links. The SMT solvers are neither linked nor shipped,
  so their licenses do not apply to the wheel.

---

## Validation

The API is exercised in four ways before a release. All of them run as
an additional job of the existing GitHub Actions workflow.

1. **Unit tests of the binding layer** (`pytest`): every public method,
   the rejection of strings for enum arguments, each exception class,
   `close()` and the context manager, interruption and timeout.
2. **Runnable examples.** The usage examples of this document are kept as
   scripts under `examples/pyebmc/`, together with the designs they
   read. CI runs them and compares their output with a stored expected
   output, so the examples in this document stay runnable.
3. **Differential tests against the command line.** For the regression
   tests under `regression/verilog` and `regression/ebmc`, a script runs
   the same model with the same options through `pyebmc` and compares
   the status of every property with the output of
   `ebmc --json-result`.
4. **Type checking.** `mypy --strict` over the package and the examples
   checks the annotations and the `py.typed` marker.

---

## Comparison with EDA Tcl Idioms

| Tcl (Cadence/Synopsys style) | pyebmc |
|-|-|
| `read_verilog top.sv` | `design.read_verilog("top.sv")` |
| `set_top top` | `design.set_top("top")` |
| `elaborate` | `design.elaborate()` |
| `check_property -bound 10` | `design.check_property(bound=10)` |
| `get_property_status p1` | `design.get_property("top.p1").status` |
| `report_property -format json` | `design.report_properties(format=ReportFormat.JSON)` |
| `write_vcd -file out.vcd` | `design.get_trace(prop).write_vcd("out.vcd")` |
| `get_modules` | `design.modules` |
| `set_engine ic3` | `design.check_property(engine=Engine.IC3)` |
| `set_include_path`, `set_define` | `pyebmc.Design(include_dirs=[...], defines={...})` |
| `foreach p [get_properties] {...}` | `for p in design.properties: ...` |

---

## Future Extensions

- **Waveform viewer integration**: Return traces as pandas DataFrames.
- **Async check**: `await design.check_property_async(...)` for long-running checks.
- **Netlist access**: Expose the gate-level netlist for custom analysis.
  This RFC does not define a netlist API, and the first release has none.
  Reading the netlist is the planned first step. Changing it (inserting
  observers, cut points, constraints on nets) needs a design of its own
  and will be a separate RFC.
- **Expression construction**: Building `Expr` trees in Python, with
  `add_property_expr` and `add_constraint_expr`; see
  [Constructing expressions](#constructing-expressions-deferred-to-v2).
- **Reset driver module**: `design.set_reset_driver(module)`, where a
  synthesizable SystemVerilog module drives the inputs during the reset
  phase and is detached afterwards.
- **Progress callback**: `check_property(on_progress=...)` in addition to
  the log messages.
- **Coverage**: `design.report_coverage()` after BMC runs.
- **TCL compatibility shim**: A `pyebmc.tcl` module providing flat functions
  (`read_verilog(...)`, `elaborate()`, etc.) operating on a global session,
  for engineers migrating from Tcl scripts with minimal rewriting.

---

## Open Questions

1. **Properties during the reset phase.** Are properties checked in the
   time frames of the reset phase, and does `bound` count those time
   frames? EBMC's `--reset` constrains the initial state and checks
   properties from the first time frame on. Commercial formal tools
   typically start the proof in the state reached after reset, which is
   what a reset sequence of hundreds of cycles calls for.
2. **SVA in `add_property` strings.** The expression parser behind `-p`
   accepts Verilog expressions only, so `add_property` cannot take
   `s_eventually`, sequences or implications yet. This needs a parser
   entry point for SVA property expressions in the Verilog front end.
3. **Cover properties in `set_property_role`.** The first release converts
   between assertions and assumptions only. Is a conversion to or from a
   cover property needed?
4. **Netlist operations.** Which netlist operations do scripted flows
   need (reading gates, inserting observers, constraining nets)? The
   answer scopes the netlist RFC.
