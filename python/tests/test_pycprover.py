import pytest

import pycprover
import pyebmc
from pycprover import Expr, SourceLocation, Type


@pytest.fixture
def expr(counter):
    return counter.get_property("counter.p1").expr


def test_second_import_path():
    assert pyebmc.cprover.Expr is pycprover.Expr
    assert pyebmc.cprover.Type is pycprover.Type
    assert pyebmc.cprover.SourceLocation is SourceLocation


def test_structure(expr):
    assert isinstance(expr, pycprover.SvaAlwaysExpr)
    assert expr.id == "sva_always"
    assert len(expr) == 1
    assert expr.property is expr[0] or expr.property == expr[0]
    assert [o.id for o in expr] == ["<="]
    assert isinstance(expr.type, Type)
    assert not expr.is_boolean  # an SVA property type


def test_traversal(expr):
    ids = [n.id for n in expr.depth_first()]
    assert ids[0] == "sva_always"
    assert "symbol" in ids and "constant" in ids
    symbols = list(expr.find("symbol"))
    assert [s.display_name for s in symbols] == ["counter.cnt"]
    assert symbols[0].identifier == "Verilog::$root.counter.cnt"
    assert symbols[0].is_symbol
    assert symbols[0].type.id == "unsignedbv"
    assert symbols[0].type.width == 4
    assert isinstance(symbols[0].type, pycprover.UnsignedBvType)
    constant = next(expr.find("constant"))
    assert constant.is_constant
    assert constant.as_int() == 10
    assert constant.type.width == 32


def test_get_and_contains(expr):
    symbol = next(expr.find("symbol"))
    assert "identifier" in symbol
    assert "nonexistent" not in symbol
    assert symbol.get("nonexistent") is None
    assert symbol.get("identifier") == symbol.identifier


def test_source_location(expr):
    constant = next(expr.find("constant"))
    location = constant.source_location
    assert isinstance(location, SourceLocation)
    assert location.line == 6


def test_equality_and_hash(counter):
    a = counter.get_property("counter.p1").expr
    b = counter.get_property("counter.p1").expr
    c = counter.get_property("counter.p2").expr
    assert a == b and hash(a) == hash(b)
    assert a != c
    assert len({a, b, c}) == 2


def test_printing(expr):
    assert "cnt" in str(expr)
    assert "sva_always" in repr(expr)
    assert str(next(expr.find("symbol")).type) == "unsignedbv[4]"


def test_expression_text(counter):
    assert counter.get_property("counter.p1").expression == "always counter.cnt <= 10"


def test_expr_is_immutable(expr):
    with pytest.raises(AttributeError):
        expr.id = "x"
    with pytest.raises(AttributeError):
        expr.new_attribute = 1
