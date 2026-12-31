"""A constraint that holds in all time frames (Example 4 of the design,
without the per-time-frame constraints)."""

from pathlib import Path

import pyebmc

designs = Path(__file__).parent / "designs"

with pyebmc.Design() as design:
    design.read_verilog(designs / "counter.sv", systemverilog=True)
    design.set_top("counter")
    design.elaborate()

    print("without constraint:", bool(design.check_property(bound=14, property="counter.p2")))
    design.add_constraint("counter.rst == 1")
    print("with constraint:", bool(design.check_property(bound=14, property="counter.p2")))
