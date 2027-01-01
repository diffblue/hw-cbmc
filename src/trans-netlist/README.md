# trans-netlist: bit-level transition systems

This directory represents a hardware design as a sequential And-Inverter
Graph (AIG), simplifies it, and provides it to the bit-level engines: IC3,
the BDD engine and netlist BMC.

**Status:** this document specifies the target design. The code is being
moved to it step by step, and parts of it may not be implemented yet.

```
 word-level          transition_aigt           simplified_aigt
 transition  ----->  + netlist_symbolst -----> (smaller AIG, map) ---> engine
 system     convert  (the original AIG)  simplify                        |
                            ^                                            |
                            +------- trace: map back, simulate, check ---+
```

## Data structure

### Nodes and edges

A node is an AND gate, a register or an input. An edge is a `literalt`: the
variable number is the node number, and the sign is the negation. There are
no inverter nodes.

```cpp
struct nodet
{
  literalt a, b; // AND: the operands; leaf: a tag and a table index
};
```

Registers and inputs are the leaves of the graph. Their data is in side
tables, which keeps a node at eight bytes:

```cpp
struct registert
{
  literalt::var_not node;
  literalt next;   // the next-state function
  literalt init;   // false, true, or the register itself: no fixed value
  bv_varidt label; // identifier and bit number
};

struct inputt
{
  literalt::var_not node;
  std::optional<bv_varidt> label; // none for a nondeterministic choice
};
```

The label is turned into a string only when it is printed.

### Transition system

`transition_aigt` adds the constraints, each a list of literals that is read
as a conjunction:

| Member | Meaning |
|---|---|
| `initial` | holds in the initial state; only what `registert::init` cannot express |
| `constraints` | holds in every state, including one without successor |
| `transition` | holds on every transition, i.e., not required in the last state of a finite trace |

### Invariants

1. The operands of an AND node are not constant, are over different nodes,
   and are ordered: `a < b`.
2. The operands of an AND node have smaller node numbers than the node. A
   single pass over the nodes in ascending order hence evaluates the graph.
3. No two AND nodes have the same operands.
4. `next` is not an operand. It may refer to any node, and is the only way
   to form a cycle.
5. Constants are `const_literal(...)`, as in the rest of the solver stack;
   there is no constant node. Only `next`, `init`, the constraints and the
   roots of a client can be constant.

Nodes are only appended, never modified. The `next` and `init` of a register
are set after the register has been created.

### Names

`netlist_symbolst` maps the identifiers of the design to their type and to
the literals of their bits, in a deterministic order. It covers wires and
outputs as well as registers and inputs. It belongs to the original AIG and
is used for:

* looking up symbols during the conversion,
* word-level values in traces,
* the printers and the AIGER writer.

Engines do not use it. A wire that no root depends on does not keep its logic
alive.

## Construction

`aig_prop_baset` implements `propt` on top of `aigt::land`, so that `boolbvt`
can convert expressions to an AIG. `land(a, b)` applies, in this order:

1. constant folding, `a & a = a` and `a & !a = false`;
2. rules that look at the operands of an operand:
   `a & (a & b) = a & b`, `a & !(a & b) = a & !b`, `a & (!a & b) = false` and
   `a & !(!a & b) = a`;
3. structural hashing: an existing node with the same operands is reused.

XOR and if-then-else are not node kinds. Clients that benefit from them
detect the pattern of AND nodes.

The conversion creates the literals of all properties, atomic propositions
and assumptions. Engines do not convert expressions. Reading the next-state
value of anything but a register is an error.

## Simplification

```cpp
struct simplified_aigt
{
  transition_aigt aig;
  bvt roots;    // the roots, as literals of aig
  aig_mapt map; // original node -> literal of aig, or removed
};

simplified_aigt simplify(
  const transition_aigt &,
  const bvt &roots,
  const aig_simplify_optionst &,
  message_handlert &);
```

The roots are the literals that the client is interested in, e.g., its
properties.

### Rebuilding

All passes are built on one operation, which copies the part of the graph
that is reachable from the roots, and applies a substitution:

```
rebuild(source, substitution, roots) -> (destination, map)
```

It is a depth-first traversal with an explicit stack. It does not go by node
number, as a node may be replaced by one with a larger number. New nodes are
created with `land`, and hence, folding and hashing apply to the result of
the substitution. The maps of successive passes are composed.

### Passes

| # | Pass | Removes |
|---|---|---|
| 1 | Initial-state splitting | conjuncts of `initial` that fix the value of a register; they become its `init` |
| 2 | Cone of influence | everything the roots and the constraints do not depend on |
| 3 | Input elimination | an input `i` with a constraint `i <-> f`, where `f` does not depend on `i` |
| 4 | Constant registers | registers that keep their initial value, by ternary simulation |
| 5 | Structural register merging | registers with the same `next` and the same fixed `init` |
| 6 | SAT sweeping | nodes that are equivalent for all values of the leaves |
| 7 | Sequential sweeping | nodes that are equivalent in all reachable states |

Passes 4 and 5 are repeated until nothing changes. The cone of influence is
computed again at the end.

**Cone of influence.** The cone is closed under the operands of AND nodes and
under `next`. The constraints are always part of it. A conjunct of `initial`
may be dropped if it shares no leaf with the cone and the dropped conjuncts
are satisfiable together; otherwise, there is no initial state.

**Constant registers.** The simulation starts in the initial state, with all
inputs unknown. A register whose value changes becomes unknown. The result
over-approximates the reachable states, so the constraints can be ignored.

**SAT sweeping.**

1. Simulate random patterns, 64 per word. Nodes with equal or complementary
   signatures form the candidate classes.
2. Visit the nodes in topological order, building the new AIG. If the new
   node is not already equal to its representative, show the equivalence with
   two SAT queries with a conflict budget, one per direction. Only the cones
   of the two nodes are given to the solver.
3. Merge the nodes if both queries are unsatisfiable. A model is a new
   pattern, and refines the classes. If the budget is exhausted, keep both
   nodes.

A simulation run visits the entire graph, so up to 64 new patterns share one.
A class gives one pattern per run, and its remaining candidates wait for the
refinement. The effort is limited by the number of propagations of the SAT
solver, which, unlike the run time, is deterministic.

**Sequential sweeping.** This is van Eijk's simultaneous induction. The
candidate classes are from simulation that starts in the initial state.

1. Base case: refine the classes until they hold in all initial states.
2. Step: assume all candidate equivalences in the current state, by merging
   the nodes, and check them in the next state. A counterexample refines the
   classes, and the step is repeated.
3. Merge once all equivalences are inductive. Nothing is merged if the
   resource limit is hit, as the equivalences are proved together.

The constraints may be assumed in both. Registers are done first, then all
nodes.

### Soundness

Every trace of the simplified system is the projection of a trace of the
original system with the same length, and vice versa.

**An equivalence that follows from a constraint must not be used to simplify
that constraint.** Given the constraint `l <-> r`, replacing `r` by `l`
turns it into `true`, and the constraint is lost. Hence:

* input elimination requires that `f` does not depend on `i`, which makes the
  constraint a definition of `i`, and only uses `constraints`, as `transition`
  need not hold in the last state;
* SAT sweeping does not assume the constraints;
* sequential sweeping may assume them, as it proves that each equivalence is
  preserved by every transition that satisfies them.

Passes 4, 5 and 7 preserve the reachable states only. This is sufficient for
an engine whose verdict is about the initial states, including for CTL.

## Traces

An engine gives the values of the leaves of the simplified AIG in each
timeframe. The trace of the design is obtained as follows:

1. Give each leaf of the original AIG its value, using the map. In the
   initial state, a removed register has the value given by `init`, or by a
   model of the dropped conjuncts of `initial`. A removed input is 0.
2. Simulate the original AIG, which gives the registers in the later
   timeframes, and all wires and outputs.
3. Check that the constraints hold, and that the property fails.

The last step validates the counterexample independently of the simplifier
and the engine. The word-level values are from `netlist_symbolst`.

## Engines

### IC3

* With `--simplify-netlist`, the design is simplified once, with all
  properties as roots. Each property then gets a copy that is reduced to its
  cone of influence.
* The conjunction of the constraints, and the property weakened by it, are
  AIG nodes that are added before the encoding.
* The SAT variable of a node is its node number. The solver reads gates,
  registers and inputs from the AIG, and needs no maps of its own.
* An AND node has the three clauses of the Tseitin encoding, as IC3 decides
  the leaves only and relies on propagation for the gates.

### BDD engine

* The roots are the atomic propositions and the assumptions.
* There is a current-state variable for each register and input. The variable
  order is given by the labels: bit number first, then identifier.
* The BDDs are built in the order of the nodes. The BDD of a node is released
  after its last use.

### Netlist BMC

* Each timeframe maps nodes to solver literals.
* A register in timeframe `t + 1` is the literal of its `next` in timeframe
  `t`. There is no additional variable.
* `transition` is not asserted in the last timeframe.

### Old IC3

`--old-ic3` uses an adapter that generates the `var_mapt` it expects from the
AIG and `netlist_symbolst`. Nothing else may use the adapter. It is removed
together with that engine.

## Adding a pass

1. Compute a substitution, and apply it with `rebuild`.
2. State which traces the pass preserves, and whether it uses the
   constraints; see [Soundness](#soundness).
3. Return the map, so that traces can be mapped back.
4. Respect the resource limits in `aig_simplify_optionst`. Giving up must
   leave a correct system.
5. Be deterministic: use fixed random seeds, and do not iterate over
   unordered containers.
6. Add unit tests in `unit/trans-netlist/`.
