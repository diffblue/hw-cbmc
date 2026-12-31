"""Exception hierarchy of pyebmc."""

from __future__ import annotations

from typing import Optional


class EbmcError(Exception):
    """Base exception for all pyebmc errors."""


class EbmcSourceError(EbmcError):
    """Base class of the errors that point at a place in a source file or
    in an expression string."""

    file: Optional[str]
    line: Optional[int]
    message: str

    def __init__(
        self,
        message: str,
        file: Optional[str] = None,
        line: Optional[int] = None,
    ) -> None:
        super().__init__(message)
        self.message = message
        self.file = file
        self.line = line

    def __str__(self) -> str:
        if self.file is None:
            return self.message
        if self.line is None:
            return f"{self.file}: {self.message}"
        return f"{self.file}:{self.line}: {self.message}"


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

    def __str__(self) -> str:
        return f"property not found: {self.args[0]}" if self.args else ""
