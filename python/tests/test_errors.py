import pytest

import pyebmc
from pyebmc import Design


def test_parse_error():
    with Design() as design:
        with pytest.raises(pyebmc.ParseError) as info:
            design.read_verilog_string("module m(; endmodule", filename="bad.v")
    assert info.value.file == "bad.v"
    assert info.value.line == 1
    assert "syntax error" in info.value.message
    assert isinstance(info.value, pyebmc.EbmcSourceError)
    assert str(info.value).startswith("bad.v:1: ")


def test_missing_file():
    with Design() as design:
        with pytest.raises(pyebmc.ParseError):
            design.read_verilog("/nonexistent/file.v")


def test_elaboration_error():
    with Design() as design:
        design.read_verilog_string(
            "module m(input a);\n wire b = c;\nendmodule",
            systemverilog=True,
            filename="x.sv",
        )
        design.set_top("m")
        with pytest.raises(pyebmc.ElaborationError) as info:
            design.elaborate()
    assert info.value.file == "x.sv"
    assert info.value.line == 2


def test_unknown_top():
    with Design() as design:
        design.read_verilog_string("module m; endmodule", systemverilog=True)
        design.set_top("nope")
        with pytest.raises(pyebmc.ElaborationError):
            design.elaborate()


def test_expression_errors(counter):
    with pytest.raises(pyebmc.TypecheckError):
        counter.add_property("q", "counter.zzz == 1")
    with pytest.raises(pyebmc.ParseError):
        counter.add_property("q", "counter.cnt ==")
    with pytest.raises(pyebmc.TypecheckError):
        counter.add_constraint("counter.zzz")
    # a failed call leaves the design unchanged
    assert [p.name for p in counter.properties].count("counter.q") == 0
    assert counter.check_property(bound=3, property="counter.p3")


def test_exception_hierarchy():
    assert issubclass(pyebmc.ParseError, pyebmc.EbmcSourceError)
    assert issubclass(pyebmc.ElaborationError, pyebmc.EbmcSourceError)
    assert issubclass(pyebmc.TypecheckError, pyebmc.EbmcSourceError)
    assert issubclass(pyebmc.EbmcSourceError, pyebmc.EbmcError)
    assert issubclass(pyebmc.SolverError, pyebmc.EbmcError)
    assert issubclass(pyebmc.PropertyNotFoundError, pyebmc.EbmcError)
    assert issubclass(pyebmc.PropertyNotFoundError, KeyError)
