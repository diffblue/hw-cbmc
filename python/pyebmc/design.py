"""The Design class: the session object of pyebmc."""

from __future__ import annotations

import enum
import json
import logging
import os
import xml.etree.ElementTree as ET
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Sequence, Union

from . import _engine
from .module import Module
from .property import Property, PropertyRole, ProveResult
from .trace import Trace

PathLike = Union[str, "os.PathLike[str]"]

_log = logging.getLogger("pyebmc")


class Engine(enum.Enum):
    BMC = "bmc"  # bounded model checking
    K_INDUCTION = "k-induction"  # base case and step case, k = bound
    K_INDUCTION_STEP = "k-induction-step"  # step case only
    IC3 = "ic3"  # unbounded, bit-level
    BDD = "bdd"  # unbounded, BDD-based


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


# CBMC message levels
_LEVEL_ERROR = 1
_LEVEL_WARNING = 2
_LEVEL_STATUS = 6


def _log_message(
    level: int, text: str, file: Optional[str], line: Optional[int]
) -> None:
    """Routes the messages of the engine to the logging module."""
    if level <= _LEVEL_ERROR:
        py_level = logging.ERROR
    elif level <= _LEVEL_WARNING:
        py_level = logging.WARNING
    elif level <= _LEVEL_STATUS:
        py_level = logging.INFO
    else:
        py_level = logging.DEBUG

    if _log.isEnabledFor(py_level):
        if file is not None:
            text = f"{file}:{line}: {text}" if line is not None else f"{file}: {text}"
        _log.log(py_level, "%s", text)


def _require(value: object, cls: type, what: str) -> None:
    if not isinstance(value, cls):
        raise TypeError(
            f"{what} must be a member of {cls.__name__}, not {type(value).__name__}"
        )


def _defines(defines: Optional[Mapping[str, str]]) -> Dict[str, str]:
    return {} if defines is None else {str(k): str(v) for k, v in defines.items()}


def _dirs(include_dirs: Optional[Sequence[PathLike]]) -> List[str]:
    return [] if include_dirs is None else [os.fspath(d) for d in include_dirs]


class Design:
    """A verification session: sources, the elaborated design, its
    properties and their results."""

    def __init__(
        self,
        *,
        verbosity: int = _LEVEL_STATUS,
        solver: Solver = Solver.MINISAT,
        defines: Optional[Mapping[str, str]] = None,
        include_dirs: Optional[Sequence[PathLike]] = None,
    ) -> None:
        _require(solver, Solver, "solver")
        self._session: Optional[Any] = _engine.Session(
            verbosity,
            solver.value,
            _defines(defines),
            _dirs(include_dirs),
            _log_message,
        )

    # lifecycle

    def close(self) -> None:
        """Release the design and everything the engine holds for it.
        Calling close() a second time does nothing. Any other method
        raises EbmcError once the design is closed."""
        if self._session is not None:
            self._session.close()
            self._session = None

    def __enter__(self) -> "Design":
        return self

    def __exit__(self, exc_type: object, exc_value: object, traceback: object) -> None:
        self.close()

    @property
    def _s(self) -> Any:
        if self._session is None:
            from .exceptions import EbmcError

            raise EbmcError("the design is closed")
        return self._session

    # reading

    def read_verilog(
        self,
        path: PathLike,
        *,
        systemverilog: bool = False,
        defines: Optional[Mapping[str, str]] = None,
        include_dirs: Optional[Sequence[PathLike]] = None,
    ) -> None:
        self._s.read_verilog(
            os.fspath(path), systemverilog, _defines(defines), _dirs(include_dirs)
        )

    def read_verilog_string(
        self,
        source: str,
        *,
        systemverilog: bool = False,
        filename: str = "<string>",
        defines: Optional[Mapping[str, str]] = None,
    ) -> None:
        """Read Verilog/SystemVerilog source from a Python string."""
        self._s.read_verilog_string(source, systemverilog, filename, _defines(defines))

    def read_smv(self, path: PathLike) -> None:
        self._s.read_smv(os.fspath(path))

    def read_smv_string(self, source: str, *, filename: str = "<string>") -> None:
        """Read an SMV model from a Python string."""
        self._s.read_smv_string(source, filename)

    # elaboration

    def set_top(self, module_name: str) -> None:
        self._s.set_top(module_name)

    def elaborate(self) -> None:
        """Elaborate the design. Raises ElaborationError on failure."""
        self._s.elaborate()

    def set_reset(
        self,
        signal: str,
        *,
        active_high: bool = True,
        cycles: int = 1,
    ) -> None:
        """Define a reset by one signal: `signal` is active in the first
        clock cycle and inactive afterwards. This is the EBMC option
        --reset. Several cycles are not supported yet."""
        if cycles != 1:
            raise NotImplementedError("only cycles=1 is supported by EBMC")
        self._s.set_reset(signal, active_high)

    def set_reset_sequence(self, stimulus: Any) -> None:
        raise NotImplementedError(
            "set_reset_sequence needs a reset sequence in the transition system"
        )

    # verification

    def check_property(
        self,
        *,
        bound: int = 10,
        property: Union[str, Property, None] = None,
        engine: Engine = Engine.BMC,
        solver: Optional[Solver] = None,
        buechi: bool = False,
        timeout: Optional[float] = None,
    ) -> ProveResult:
        _require(engine, Engine, "engine")
        if solver is not None:
            _require(solver, Solver, "solver")
        if timeout is not None:
            raise NotImplementedError("timeouts need an interrupt in the solvers")

        data = self._s.check_property(
            bound,
            None if property is None else self._key(property),
            engine.value,
            None if solver is None else solver.value,
            buechi,
        )
        return ProveResult([Property._from_engine(p) for p in data])

    # constraints and properties

    def add_constraint(self, expression: str, *, step: Optional[int] = None) -> None:
        """Add a constraint to the verification, valid at all time
        frames. A constraint for a single time frame is not supported
        yet."""
        self._s.add_constraint(expression, step)

    def add_property(self, name: str, expression: str) -> None:
        """Add an assertion from an expression string. The expression
        has to hold in every state."""
        self._s.add_property(name, expression)

    def get_property(self, name: str) -> Property:
        """Look up one property by name or identifier. Raises
        PropertyNotFoundError."""
        return Property._from_engine(self._s.get_property(name))

    def set_property_role(
        self, property: Union[str, Property], role: PropertyRole
    ) -> None:
        """Turn an assertion into an assumption (PropertyRole.ASSUME) or
        an assumption into an assertion (PropertyRole.ASSERT)."""
        _require(role, PropertyRole, "role")
        self._s.set_property_role(self._key(property), role.value)

    def disable_property(self, property: Union[str, Property]) -> None:
        """Disable a property so it is excluded from verification."""
        self._s.set_property_enabled(self._key(property), False)

    def enable_property(self, property: Union[str, Property]) -> None:
        """Re-enable a previously disabled property."""
        self._s.set_property_enabled(self._key(property), True)

    @staticmethod
    def _key(property: Union[str, Property]) -> str:
        if isinstance(property, Property):
            return property.identifier
        if isinstance(property, str):
            return property
        raise TypeError("a property is given by name, identifier or Property")

    # traces

    def get_trace(self, property: Union[str, Property]) -> Optional[Trace]:
        """Get the trace of a property, if one is available: the
        counterexample of a refuted assertion, or the witness of a
        cover property that was reached."""
        data = self._s.get_trace(self._key(property))
        return None if data is None else Trace._from_engine(data)

    def random_traces(
        self,
        *,
        count: int = 1,
        steps: int = 10,
        seed: Optional[int] = None,
    ) -> List[Trace]:
        return [
            Trace._from_engine(t) for t in self._s.random_traces(count, steps, seed)
        ]

    # reports

    def report_properties(self, *, format: ReportFormat = ReportFormat.TEXT) -> str:
        """Return formatted property report."""
        _require(format, ReportFormat, "format")
        rows = [
            {
                "name": p.name,
                "identifier": p.identifier,
                "role": p.role.value,
                "expression": p.expression,
                "status": p.status.value,
                "bound": p.bound,
                "failure_reason": p.failure_reason,
            }
            for p in self.properties
        ]
        return _format_rows(rows, "property", format)

    def report_modules(self, *, format: ReportFormat = ReportFormat.TEXT) -> str:
        _require(format, ReportFormat, "format")
        rows = [
            {
                "name": m.name,
                "identifier": m.identifier,
                "mode": m.mode,
                "file": m.file,
                "line": m.line,
            }
            for m in self.modules
        ]
        return _format_rows(rows, "module", format)

    # queries

    @property
    def modules(self) -> List[Module]:
        return [
            Module(m.name, m.identifier, m.mode, m.file, m.line)
            for m in self._s.modules()
            if m.name != "$root"  # the root of the elaborated hierarchy
        ]

    @property
    def properties(self) -> List[Property]:
        return [Property._from_engine(p) for p in self._s.get_properties()]

    @property
    def state_variables(self) -> List[str]:
        return list(self._s.state_variables())

    @property
    def inputs(self) -> List[str]:
        return list(self._s.inputs())


def _format_rows(rows: List[Dict[str, Any]], tag: str, format: ReportFormat) -> str:
    if format is ReportFormat.JSON:
        return json.dumps(rows, indent=2)

    if format is ReportFormat.XML:
        root = ET.Element(tag + "s")
        for row in rows:
            element = ET.SubElement(root, tag)
            for key, value in row.items():
                if value is not None:
                    element.set(key, str(value))
        return ET.tostring(root, encoding="unicode")

    lines = []
    for row in rows:
        fields = [f"{k}={v}" for k, v in row.items() if v is not None and k != "name"]
        lines.append(f"{row['name']}: " + " ".join(fields))
    return "\n".join(lines)
