"""Module introspection."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Optional


@dataclass(frozen=True)
class Module:
    name: str
    identifier: str
    mode: str  # "Verilog", "SMV", etc.
    file: Optional[str]
    line: Optional[int]
