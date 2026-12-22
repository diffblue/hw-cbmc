---- MODULE widened_range1 ----
EXTENDS Naturals
VARIABLE v
Init == v = 0
Next == v < 3 /\ v' = v + 1
\* Next is guarded, but the guard does not narrow the domain of v
Inv == \A i \in 1..v : i <= 3
====
