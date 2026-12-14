"""pycprover.Expr: expression nodes of the CBMC intermediate representation."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Dict, Iterator, Optional, Tuple, Type as _PyType

from .type import Type


@dataclass(frozen=True)
class SourceLocation:
    file: Optional[str]
    line: Optional[int]
    column: Optional[int]
    function: Optional[str]


class Expr:
    """Immutable expression node. Wraps CBMC's exprt."""

    __slots__ = ("_raw",)

    def __init__(self, raw: Any) -> None:
        self._raw = raw

    @staticmethod
    def _wrap(raw: Any) -> "Expr":
        """Wrap a raw C++ expression into the matching Python subclass."""
        cls = _EXPR_REGISTRY.get(raw.id, Expr)
        return cls(raw)

    @property
    def id(self) -> str:
        """Node kind identifier (e.g. 'and', 'not', 'symbol', 'constant',
        'sva_always', 'G', 'U', etc.)."""
        return str(self._raw.id)

    @property
    def type(self) -> Type:
        """The type of this expression."""
        return Type._wrap(self._raw.type)

    @property
    def operands(self) -> Tuple["Expr", ...]:
        """Ordered child expressions."""
        return tuple(Expr._wrap(o) for o in self._raw.operands)

    # iteration

    def __iter__(self) -> Iterator["Expr"]:
        return iter(self.operands)

    def __len__(self) -> int:
        return len(self._raw.operands)

    def __getitem__(self, index: int) -> "Expr":
        return self.operands[index]

    # named attributes

    def get(self, key: str) -> Optional[str]:
        """Get a string-valued named attribute by key, e.g. 'identifier'
        of a symbol or 'value' of a constant. Returns None if not
        present. This mirrors irept::get: for an attribute that holds a
        tree, the result is the id of its root node only."""
        value = self._raw.get(key)
        return None if value is None else str(value)

    def __contains__(self, key: str) -> bool:
        return bool(self._raw.has(key))

    # printing

    def __str__(self) -> str:
        return str(self._raw)

    def __repr__(self) -> str:
        return f"<pycprover.Expr id={self.id!r} operands={len(self)}>"

    # structural equality and hashing

    def __eq__(self, other: object) -> bool:
        return isinstance(other, Expr) and self._raw == other._raw

    def __hash__(self) -> int:
        return int(hash(self._raw))

    # traversal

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

    # predicates

    @property
    def is_constant(self) -> bool:
        return self.id == "constant"

    @property
    def is_symbol(self) -> bool:
        return self.id == "symbol"

    @property
    def is_boolean(self) -> bool:
        return self.type.id == "bool"

    @property
    def source_location(self) -> Optional[SourceLocation]:
        """Source file/line where this expression was defined, if
        available."""
        d = self._raw.source_location()
        return None if d is None else SourceLocation(**d)


class SymbolExpr(Expr):
    """Specialization for symbol expressions (id == 'symbol')."""

    __slots__ = ()

    @property
    def identifier(self) -> str:
        """The full symbol identifier."""
        return self.get("identifier") or ""

    @property
    def display_name(self) -> str:
        """Short display name: the identifier without the language
        prefix and the root scope."""
        name = self.identifier
        if "::" in name:
            name = name.split("::", 1)[1]
        if name.startswith("$root."):
            name = name[len("$root."):]
        return name


class ConstantExpr(Expr):
    """Specialization for constant expressions (id == 'constant')."""

    __slots__ = ()

    @property
    def value(self) -> str:
        """The constant value as a string, as CBMC stores it."""
        return self.get("value") or ""

    def as_int(self) -> int:
        """Interpret the constant as a Python integer."""
        t = self.type
        if t.is_bool:
            return 1 if self.value == "true" else 0
        value = int(self.value, 16)
        width = t.width
        if t.is_signed and width and value >= 1 << (width - 1):
            value -= 1 << width
        return value


class _UnaryTemporal(Expr):
    __slots__ = ()

    @property
    def property(self) -> Expr:
        return self.operands[0]


class SvaAlwaysExpr(_UnaryTemporal):
    """SVA 'always' property (id == 'sva_always')."""

    __slots__ = ()


class SvaEventuallyExpr(_UnaryTemporal):
    """SVA 's_eventually' (id == 'sva_s_eventually')."""

    __slots__ = ()


class GExpr(_UnaryTemporal):
    """LTL 'G' (globally) operator."""

    __slots__ = ()


class FExpr(_UnaryTemporal):
    """LTL 'F' (finally) operator."""

    __slots__ = ()


class UExpr(Expr):
    """LTL 'U' (until) operator."""

    __slots__ = ()

    @property
    def left(self) -> Expr:
        return self.operands[0]

    @property
    def right(self) -> Expr:
        return self.operands[1]


_EXPR_REGISTRY: Dict[str, _PyType[Expr]] = {
    "symbol": SymbolExpr,
    "constant": ConstantExpr,
    "sva_always": SvaAlwaysExpr,
    "sva_s_eventually": SvaEventuallyExpr,
    "G": GExpr,
    "F": FExpr,
    "U": UExpr,
}
