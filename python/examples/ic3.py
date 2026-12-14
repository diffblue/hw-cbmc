"""Unbounded verification (Example 2 of the design)."""

from pathlib import Path

import pyebmc

designs = Path(__file__).parent / "designs"

with pyebmc.Design() as design:
    design.read_verilog(designs / "counter.sv", systemverilog=True)
    design.set_top("counter")
    design.elaborate()

    for engine in (pyebmc.Engine.IC3, pyebmc.Engine.BDD):
        result = design.check_property(engine=engine, property="counter.p1")
        print(engine.name, result.all_proved)
