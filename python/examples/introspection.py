"""Design introspection and expression trees (Example 7 of the design)."""

from pathlib import Path

import pyebmc

designs = Path(__file__).parent / "designs"

with pyebmc.Design() as design:
    design.read_verilog(designs / "counter.sv", systemverilog=True)
    design.set_top("counter")
    design.elaborate()

    print("Modules:", [m.name for m in design.modules])
    print("Inputs:", design.inputs)
    print("State variables:", design.state_variables)

    for prop in design.properties:
        print(f"{prop.name}: {prop.expression}")
        print(f"  expr id: {prop.expr.id}, type: {prop.expr.type.id}")
        for op in prop.expr:
            print(f"    operand: {op.id}")
        for symbol in prop.expr.find("symbol"):
            print(f"    references signal: {symbol.display_name}")
