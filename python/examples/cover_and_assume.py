"""Cover properties and assume-guarantee (Example 8 of the design)."""

from pathlib import Path

from pyebmc import Design, Engine, PropertyRole

designs = Path(__file__).parent / "designs"

with Design() as design:
    design.read_verilog(designs / "counter.sv", systemverilog=True)
    design.set_top("counter")
    design.elaborate()

    # without a reset, the counter counts up to 12
    design.add_constraint("counter.rst == 0")

    result = design.check_property(bound=12)
    for prop in result.properties:
        if prop.role is PropertyRole.COVER:
            if prop.has_trace:
                trace = design.get_trace(prop)
                assert trace is not None
                print(f"{prop.name} reached after {trace.steps - 1} cycles")
            else:
                print(f"{prop.name} not reached within bound {prop.bound}")

    # Prove a lemma, then use it as an assumption for another property
    lemma = design.get_property("counter.p1")
    if design.check_property(property=lemma, engine=Engine.IC3):
        design.set_property_role(lemma, PropertyRole.ASSUME)
        print("lemma is now", design.get_property(lemma.name).status.value)
