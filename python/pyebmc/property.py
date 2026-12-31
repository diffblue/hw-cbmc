"""Properties and the results of checking them."""

from __future__ import annotations

import enum
from dataclasses import dataclass
from typing import List, Optional

from pycprover import Expr

from . import _engine


class PropertyRole(enum.Enum):
    ASSERT = "assert"
    ASSUME = "assume"
    COVER = "cover"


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


@dataclass
class Property:
    """A snapshot of a property: it holds the status at the time it was
    obtained from the design."""

    name: str
    identifier: str
    role: PropertyRole
    expr: Expr
    expression: str
    status: PropertyStatus
    bound: Optional[int] = None
    failure_reason: Optional[str] = None
    proof_method: Optional[str] = None
    _has_trace: bool = False

    @property
    def proved(self) -> bool:
        """The status is PROVED or PROVED_UP_TO_BOUND."""
        return self.status in (
            PropertyStatus.PROVED,
            PropertyStatus.PROVED_UP_TO_BOUND,
        )

    @property
    def refuted(self) -> bool:
        """The status is REFUTED."""
        return self.status is PropertyStatus.REFUTED

    @property
    def has_trace(self) -> bool:
        """Design.get_trace returns a trace for this property."""
        return self._has_trace

    @classmethod
    def _from_engine(cls, data: _engine.PropertyData) -> "Property":
        return cls(
            name=data.name,
            identifier=data.identifier,
            role=PropertyRole(data.role),
            expr=Expr._wrap(data.expr),
            expression=data.expression,
            status=PropertyStatus(data.status),
            bound=data.bound,
            failure_reason=data.failure_reason,
            proof_method=data.proof_method,
            _has_trace=data.has_trace,
        )


@dataclass(frozen=True)
class ProveResult:
    properties: List[Property]
    timed_out: bool = False

    @property
    def all_proved(self) -> bool:
        """Every checked property is proved (Property.proved).
        Assumptions and disabled properties are not counted."""
        return all(
            p.proved
            for p in self.properties
            if p.role is not PropertyRole.ASSUME
            and p.status not in (PropertyStatus.ASSUMED, PropertyStatus.DISABLED)
        )

    @property
    def has_counterexample(self) -> bool:
        """Some assertion is refuted."""
        return any(
            p.refuted and p.role is PropertyRole.ASSERT for p in self.properties
        )

    def __bool__(self) -> bool:
        """True if all properties are proved."""
        return self.all_proved
