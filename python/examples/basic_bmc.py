"""BMC with a trace of a refuted property (Example 1 of the design)."""

import tempfile
from pathlib import Path

import pyebmc

designs = Path(__file__).parent / "designs"

with pyebmc.Design(solver=pyebmc.Solver.MINISAT) as design:
    design.read_verilog(designs / "counter.sv", systemverilog=True)
    design.set_top("counter")
    design.elaborate()

    result = design.check_property(bound=20)

    if result:
        print("All properties proved within bound 20")
    else:
        for prop in result.properties:
            print(f"{prop.name}: {prop.status.value}")
            if prop.refuted:
                trace = design.get_trace(prop)
                assert trace is not None
                print(f"  counterexample with {trace.steps} time frames")
                with tempfile.TemporaryDirectory() as tmp:
                    trace.write_vcd(Path(tmp) / f"{prop.name}.vcd")
