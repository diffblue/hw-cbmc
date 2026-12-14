import logging

import pytest

import pyebmc
from pyebmc import Design, Engine, PropertyRole, PropertyStatus, ReportFormat, Solver

from conftest import COUNTER


def statuses(result):
    return {p.name: p.status for p in result.properties}


def test_bmc(counter):
    result = counter.check_property(bound=20)
    s = statuses(result)
    assert s["counter.p1"] is PropertyStatus.REFUTED
    assert s["counter.p2"] is PropertyStatus.REFUTED
    assert s["counter.p3"] is PropertyStatus.PROVED_UP_TO_BOUND
    assert s["counter.c1"] is PropertyStatus.PROVED  # reached
    assert s["counter.c2"] is PropertyStatus.REFUTED_UP_TO_BOUND
    assert result.has_counterexample
    assert not result
    assert not result.all_proved
    assert not result.timed_out
    p3 = counter.get_property("counter.p3")
    assert p3.bound == 20
    assert p3.proved and not p3.refuted


def test_bmc_proves_within_bound(counter):
    result = counter.check_property(bound=5, property="counter.p1")
    assert result
    assert [p.name for p in result.properties] == ["counter.p1"]


def test_property_by_identifier_and_object(counter):
    p = counter.get_property("counter.p1")
    assert counter.get_property(p.identifier).name == "counter.p1"
    assert counter.check_property(bound=5, property=p).all_proved
    assert counter.check_property(bound=5, property=p.identifier).all_proved


def test_engines(counter):
    for engine in (Engine.K_INDUCTION, Engine.IC3, Engine.BDD):
        result = counter.check_property(bound=3, engine=engine, property="counter.p3")
        assert result.all_proved, engine
    result = counter.check_property(engine=Engine.IC3, property="counter.p1")
    assert result.has_counterexample


def test_k_induction_step_is_not_available(counter):
    with pytest.raises(NotImplementedError):
        counter.check_property(engine=Engine.K_INDUCTION_STEP)


def test_enums_only(counter):
    with pytest.raises(TypeError):
        counter.check_property(engine="ic3")
    with pytest.raises(TypeError):
        counter.check_property(solver="minisat")
    with pytest.raises(TypeError):
        Design(solver="minisat")
    with pytest.raises(TypeError):
        counter.report_properties(format="json")
    with pytest.raises(TypeError):
        counter.set_property_role("counter.p1", "assume")


def test_solver_not_configured(counter):
    with pytest.raises(pyebmc.SolverError):
        counter.check_property(solver=Solver.CADICAL)


def test_timeout_is_not_available(counter):
    with pytest.raises(NotImplementedError):
        counter.check_property(timeout=1.0)


def test_trace(counter):
    counter.check_property(bound=20)
    trace = counter.get_trace("counter.p1")
    assert trace.steps == 12
    assert "counter.cnt" in trace.signals
    assert trace.value("counter.cnt", 11) == "4'b1011"
    assert trace.values("counter.cnt")[:2] == ["4'b0000", "4'b0001"]
    assert list(trace.to_dict()) == trace.signals
    assert "$enddefinitions" in trace.to_vcd()
    with pytest.raises(IndexError):
        trace.value("counter.cnt", 12)
    with pytest.raises(KeyError):
        trace.value("counter.nope", 0)


def test_cover_witness_and_no_trace(counter):
    counter.check_property(bound=20)
    assert counter.get_property("counter.c1").has_trace
    assert counter.get_trace("counter.c1").steps == 4
    assert not counter.get_property("counter.c2").has_trace
    assert counter.get_trace("counter.c2") is None
    assert counter.get_trace("counter.p3") is None


def test_write_vcd(counter, tmp_path):
    counter.check_property(bound=20)
    path = tmp_path / "p1.vcd"
    counter.get_trace("counter.p1").write_vcd(path)
    assert path.read_text().startswith("$date")


def test_trace_outlives_design():
    with Design() as design:
        design.read_verilog_string(COUNTER, systemverilog=True)
        design.set_top("counter")
        design.elaborate()
        result = design.check_property(bound=20)
        trace = design.get_trace("counter.p1")
        prop = result.properties[0]
    assert trace.value("counter.cnt", 1) == "4'b0001"
    assert prop.expr.id == "sva_always"
    assert str(prop.expr)


def test_properties_are_snapshots(counter):
    before = counter.get_property("counter.p1")
    counter.check_property(bound=3)
    assert before.status is PropertyStatus.UNKNOWN
    assert counter.get_property("counter.p1").status is not PropertyStatus.UNKNOWN


def test_roles(counter):
    roles = {p.name: p.role for p in counter.properties}
    assert roles["counter.p1"] is PropertyRole.ASSERT
    assert roles["counter.c1"] is PropertyRole.COVER


def test_set_property_role(counter):
    counter.check_property(bound=20)
    counter.set_property_role("counter.p1", PropertyRole.ASSUME)
    p1 = counter.get_property("counter.p1")
    assert p1.role is PropertyRole.ASSUME
    assert p1.status is PropertyStatus.ASSUMED
    # other results are invalidated
    assert counter.get_property("counter.p3").status is PropertyStatus.UNKNOWN
    # p2 holds under the assumption cnt <= 10, up to a bound
    assert counter.check_property(bound=20, property="counter.p2")
    counter.set_property_role("counter.p1", PropertyRole.ASSERT)
    assert counter.get_property("counter.p1").status is PropertyStatus.UNKNOWN
    assert counter.get_property("counter.p1").role is PropertyRole.ASSERT


def test_role_of_cover_is_rejected(counter):
    with pytest.raises(ValueError):
        counter.set_property_role("counter.c1", PropertyRole.ASSERT)
    with pytest.raises(ValueError):
        counter.set_property_role("counter.p1", PropertyRole.COVER)


def test_disable_enable(counter):
    counter.disable_property("counter.p1")
    assert counter.get_property("counter.p1").status is PropertyStatus.DISABLED
    result = counter.check_property(bound=20)
    assert "counter.p1" not in statuses(result)
    counter.enable_property("counter.p1")
    assert counter.get_property("counter.p1").status is PropertyStatus.UNKNOWN
    assert "counter.p1" in statuses(counter.check_property(bound=20))


def test_unknown_property(counter):
    with pytest.raises(pyebmc.PropertyNotFoundError):
        counter.get_property("counter.nope")
    with pytest.raises(KeyError):
        counter.check_property(property="counter.nope")
    with pytest.raises(pyebmc.EbmcError):
        counter.disable_property("counter.nope")


def test_add_property(counter):
    counter.add_property("q", "counter.cnt < 3")
    p = counter.get_property("counter.q")
    assert p.expression == "always counter.cnt < 3"
    assert p.role is PropertyRole.ASSERT
    result = counter.check_property(bound=5, property="counter.q")
    assert result.has_counterexample
    assert counter.get_trace("counter.q").steps == 4


def test_add_constraint(counter):
    counter.add_constraint("counter.rst == 0")
    p = [p for p in counter.properties if p.role is PropertyRole.ASSUME]
    assert len(p) == 1
    assert p[0].status is PropertyStatus.ASSUMED
    with pytest.raises(NotImplementedError):
        counter.add_constraint("counter.rst == 0", step=3)


def test_constraint_has_an_effect():
    with Design() as design:
        design.read_verilog_string(
            """
            module m(input clk, input x);
              reg [3:0] c;
              initial c = 0;
              always @(posedge clk) if (x) c <= c + 1;
              p: assert property (@(posedge clk) c == 0);
            endmodule
            """,
            systemverilog=True,
        )
        design.set_top("m")
        design.elaborate()
        assert design.check_property(bound=3).has_counterexample
        design.add_constraint("m.x == 0")
        assert design.check_property(bound=3).all_proved


def test_set_reset():
    source = """
        module m(input clk, input rst);
          p: assert property (@(posedge clk) rst);
        endmodule
        """
    with Design() as design:
        design.read_verilog_string(source, systemverilog=True)
        design.set_top("m")
        design.elaborate()
        assert design.check_property(bound=0).has_counterexample
    with Design() as design:
        design.read_verilog_string(source, systemverilog=True)
        design.set_top("m")
        design.set_reset("m.rst")
        design.elaborate()
        # the reset is active in the first time frame only
        assert design.check_property(bound=0)
        assert design.check_property(bound=1).has_counterexample
    with Design() as design:
        design.read_verilog_string(source, systemverilog=True)
        design.set_top("m")
        design.set_reset("m.rst", active_high=False)
        design.elaborate()
        assert design.check_property(bound=0).has_counterexample
        with pytest.raises(NotImplementedError):
            design.set_reset("m.rst", cycles=2)
        with pytest.raises(NotImplementedError):
            design.set_reset_sequence([{"m.rst": 1}])


def test_introspection(counter):
    assert [m.name for m in counter.modules] == ["counter"]
    assert counter.modules[0].mode == "Verilog"
    assert counter.modules[0].line == 2
    assert counter.inputs == ["counter.clk", "counter.rst"]
    assert counter.state_variables == ["counter.cnt"]


def test_reports(counter):
    text = counter.report_properties()
    assert "counter.p1:" in text
    import json
    import xml.etree.ElementTree as ET

    rows = json.loads(counter.report_properties(format=ReportFormat.JSON))
    assert {r["name"] for r in rows} >= {"counter.p1", "counter.c1"}
    root = ET.fromstring(counter.report_properties(format=ReportFormat.XML))
    assert root.tag == "propertys" or root.tag == "properties" or len(root) > 0
    assert "counter" in counter.report_modules()
    ET.fromstring(counter.report_modules(format=ReportFormat.XML))


def test_random_traces(counter):
    traces = counter.random_traces(count=3, steps=5, seed=1)
    assert len(traces) == 3
    # a trace of n steps has n+1 time frames
    assert all(t.steps == 6 for t in traces)
    again = counter.random_traces(count=3, steps=5, seed=1)
    assert [t.to_dict() for t in traces] == [t.to_dict() for t in again]


def test_buechi():
    with Design() as design:
        design.read_smv_string(
            """
            MODULE main
            VAR x : 0..3;
            ASSIGN
              init(x) := 0;
              next(x) := case x = 3 : 0; TRUE : x + 1; esac;
            LTLSPEC G F x = 2
            """
        )
        design.elaborate()
        result = design.check_property(bound=10, buechi=True)
        assert result.properties[0].status is PropertyStatus.PROVED_UP_TO_BOUND


def test_smv():
    with Design() as design:
        design.read_smv_string(
            """
            MODULE main
            VAR x : 0..3;
            ASSIGN
              init(x) := 0;
              next(x) := case x = 3 : 0; TRUE : x + 1; esac;
            SPEC AG x != 5
            """
        )
        design.elaborate()
        assert [m.mode for m in design.modules] == ["SMV"]
        assert design.check_property(engine=Engine.BDD).all_proved


def test_files_and_defines(tmp_path):
    (tmp_path / "defs.vh").write_text("`define WIDTH 4\n")
    (tmp_path / "top.sv").write_text(
        """
        `include "defs.vh"
        module top(input clk);
          reg [`WIDTH-1:0] r;
          initial r = `INIT;
          always @(posedge clk) r <= r;
          p: assert property (@(posedge clk) r == `INIT);
        endmodule
        """
    )
    with Design(include_dirs=[tmp_path], defines={"INIT": "5"}) as design:
        design.read_verilog(tmp_path / "top.sv", systemverilog=True)
        design.set_top("top")
        design.elaborate()
        assert design.check_property(bound=4)
        assert design.modules[0].file == str(tmp_path / "top.sv")


def test_logging(caplog, counter):
    with caplog.at_level(logging.INFO, logger="pyebmc"):
        counter.check_property(bound=3)
    assert any("counter.p1" in r.getMessage() for r in caplog.records)
    assert all(r.name == "pyebmc" for r in caplog.records)


def test_close():
    design = Design()
    design.close()
    design.close()  # does nothing
    with pytest.raises(pyebmc.EbmcError):
        design.read_verilog_string("module m; endmodule")
    with pytest.raises(pyebmc.EbmcError):
        design.elaborate()


def test_context_manager_closes():
    with Design() as design:
        design.read_verilog_string(COUNTER, systemverilog=True)
    with pytest.raises(pyebmc.EbmcError):
        design.elaborate()


def test_state_errors():
    design = Design()
    with pytest.raises(pyebmc.EbmcError):
        design.check_property()
    with pytest.raises(pyebmc.EbmcError):
        design.properties
    design.read_verilog_string(COUNTER, systemverilog=True)
    design.elaborate()
    with pytest.raises(pyebmc.EbmcError):
        design.read_verilog_string(COUNTER, systemverilog=True)
    design.close()


def test_several_designs():
    with Design() as a, Design() as b:
        a.read_verilog_string(COUNTER, systemverilog=True)
        b.read_verilog_string(COUNTER.replace("counter", "other"), systemverilog=True)
        a.elaborate()
        b.elaborate()
        assert [m.name for m in a.modules] == ["counter"]
        assert [m.name for m in b.modules] == ["other"]
        assert a.check_property(bound=3, property="counter.p3")
        assert b.check_property(bound=3, property="other.p3")


def test_threads():
    import concurrent.futures

    def work(i):
        with Design() as design:
            design.read_verilog_string(COUNTER, systemverilog=True)
            design.set_top("counter")
            design.elaborate()
            return design.check_property(bound=i + 3, property="counter.p3").all_proved

    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        assert all(pool.map(work, range(8)))
