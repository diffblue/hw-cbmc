"""Iterative deepening (Example 5 of the design)."""

from pathlib import Path

import pyebmc

designs = Path(__file__).parent / "designs"

with pyebmc.Design() as design:
    design.read_verilog(designs / "counter.sv", systemverilog=True)
    design.set_top("counter")
    design.elaborate()

    for bound in [5, 10, 20]:
        result = design.check_property(
            bound=bound, property="counter.p2", engine=pyebmc.Engine.BMC
        )
        if not result.has_counterexample:
            print(f"No bugs found up to bound {bound}")
        else:
            print(f"Bug found with bound {bound}")
            break
