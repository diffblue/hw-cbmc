"""Traces: counterexamples and witnesses."""

from __future__ import annotations

import os
from dataclasses import dataclass, field
from typing import Dict, List, Union

from . import _engine


@dataclass(frozen=True)
class Trace:
    """A trace of a design. A trace is a self-contained value: it stays
    valid after the Design is closed."""

    steps: int
    signals: List[str]
    _values: Dict[str, List[str]] = field(repr=False, compare=False)
    _vcd: str = field(repr=False, compare=False)

    def value(self, signal: str, step: int) -> str:
        """Get signal value at a given time step."""
        if signal not in self._values:
            raise KeyError(signal)
        if not 0 <= step < self.steps:
            raise IndexError(f"step {step} is outside of 0..{self.steps - 1}")
        return self._values[signal][step]

    def values(self, signal: str) -> List[str]:
        """Get all values of a signal across time."""
        if signal not in self._values:
            raise KeyError(signal)
        return list(self._values[signal])

    def to_vcd(self) -> str:
        """Render trace as VCD string."""
        return self._vcd

    def write_vcd(self, path: Union[str, "os.PathLike[str]"]) -> None:
        """Write the trace as a VCD waveform file."""
        with open(path, "w") as f:
            f.write(self._vcd)

    def to_dict(self) -> Dict[str, List[str]]:
        """Signal name -> list of values per step."""
        return {s: list(self._values[s]) for s in self.signals}

    @classmethod
    def _from_engine(cls, data: _engine.TraceData) -> "Trace":
        return cls(
            steps=data.steps,
            signals=list(data.signals),
            _values=dict(data.values),
            _vcd=data.vcd,
        )
