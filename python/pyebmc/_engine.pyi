"""Type stub of the pybind11 module pyebmc._engine."""

from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Tuple

class _RawType:
    id: str
    subtypes: List[_RawType]
    def get(self, key: str) -> Optional[str]: ...
    def get_type(self, key: str) -> Optional[_RawType]: ...
    def get_expr(self, key: str) -> Optional[_RawExpr]: ...

class _RawExpr:
    id: str
    type: _RawType
    operands: List[_RawExpr]
    def get(self, key: str) -> Optional[str]: ...
    def has(self, key: str) -> bool: ...
    def source_location(self) -> Optional[Dict[str, Any]]: ...

class TraceData:
    steps: int
    signals: List[str]
    values: Dict[str, List[str]]
    vcd: str

class PropertyData:
    name: str
    identifier: str
    role: str
    expr: _RawExpr
    expression: str
    status: str
    bound: Optional[int]
    failure_reason: Optional[str]
    proof_method: Optional[str]
    has_trace: bool

class ModuleData:
    name: str
    identifier: str
    mode: str
    file: Optional[str]
    line: Optional[int]

class Session:
    def __init__(
        self,
        verbosity: int,
        solver: str,
        defines: Mapping[str, str],
        include_dirs: Sequence[str],
        log: Callable[[int, str, Optional[str], Optional[int]], None],
    ) -> None: ...
    def close(self) -> None: ...
    def read_verilog(
        self,
        path: str,
        systemverilog: bool,
        defines: Mapping[str, str],
        include_dirs: Sequence[str],
    ) -> None: ...
    def read_verilog_string(
        self,
        source: str,
        systemverilog: bool,
        filename: str,
        defines: Mapping[str, str],
    ) -> None: ...
    def read_smv(self, path: str) -> None: ...
    def read_smv_string(self, source: str, filename: str) -> None: ...
    def set_top(self, name: str) -> None: ...
    def set_reset(self, signal: str, active_high: bool) -> None: ...
    def elaborate(self) -> None: ...
    def check_property(
        self,
        bound: int,
        property: Optional[str],
        engine: str,
        solver: Optional[str],
        buechi: bool,
    ) -> List[PropertyData]: ...
    def get_properties(self) -> List[PropertyData]: ...
    def get_property(self, name: str) -> PropertyData: ...
    def add_property(self, name: str, expression: str) -> None: ...
    def add_constraint(self, expression: str, step: Optional[int]) -> None: ...
    def set_property_enabled(self, name: str, enabled: bool) -> None: ...
    def set_property_role(self, name: str, role: str) -> None: ...
    def get_trace(self, name: str) -> Optional[TraceData]: ...
    def random_traces(
        self, count: int, steps: int, seed: Optional[int]
    ) -> List[TraceData]: ...
    def modules(self) -> List[ModuleData]: ...
    def state_variables(self) -> List[str]: ...
    def inputs(self) -> List[str]: ...

class cprover:
    Type = _RawType
    Expr = _RawExpr
