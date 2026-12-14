"""pycprover.Type: type nodes of the CBMC intermediate representation."""

from __future__ import annotations

from typing import Any, Dict, Optional, Tuple, Type as _PyType


class Type:
    """Immutable type node. Wraps CBMC's typet."""

    __slots__ = ("_raw",)

    def __init__(self, raw: Any) -> None:
        self._raw = raw

    @staticmethod
    def _wrap(raw: Any) -> "Type":
        """Wrap a raw C++ type into the matching Python subclass."""
        cls = _TYPE_REGISTRY.get(raw.id, Type)
        return cls(raw)

    @property
    def id(self) -> str:
        """Type kind identifier (e.g. 'bool', 'unsignedbv', 'signedbv',
        'array', 'struct')."""
        return str(self._raw.id)

    @property
    def subtypes(self) -> Tuple["Type", ...]:
        """Sub-types."""
        return tuple(Type._wrap(t) for t in self._raw.subtypes)

    def get(self, key: str) -> Optional[str]:
        """Get a named attribute by key (e.g. 'width' for bitvectors)."""
        value = self._raw.get(key)
        return None if value is None else str(value)

    @property
    def width(self) -> Optional[int]:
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

    def __str__(self) -> str:
        return str(self._raw)

    def __repr__(self) -> str:
        return f"<pycprover.Type id={self.id!r} {self}>"

    def __eq__(self, other: object) -> bool:
        return isinstance(other, Type) and self._raw == other._raw

    def __hash__(self) -> int:
        return int(hash(self._raw))


class UnsignedBvType(Type):
    """Unsigned bitvector type (id == 'unsignedbv')."""

    __slots__ = ()

    @property
    def width(self) -> int:
        return int(self.get("width") or 0)


class SignedBvType(Type):
    """Signed bitvector type (id == 'signedbv')."""

    __slots__ = ()

    @property
    def width(self) -> int:
        return int(self.get("width") or 0)


class ArrayType(Type):
    """Array type (id == 'array')."""

    __slots__ = ()

    @property
    def element_type(self) -> Type:
        return Type._wrap(self._raw.get_type("subtype"))

    @property
    def size(self) -> Any:
        """Array size expression."""
        from .expr import Expr

        return Expr._wrap(self._raw.get_expr("size"))


_TYPE_REGISTRY: Dict[str, _PyType[Type]] = {
    "unsignedbv": UnsignedBvType,
    "signedbv": SignedBvType,
    "array": ArrayType,
}
