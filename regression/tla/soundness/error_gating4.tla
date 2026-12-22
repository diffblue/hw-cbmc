---- MODULE error_gating4 ----
EXTENDS Naturals
VARIABLE x
f == [i \in 0..2 |-> 0]
Init == x = 0
Next == x < 3 /\ x' = x + 1
\* f[x'] fails in the step to x = 3
Box == [][f[x'] = 0 /\ x' < 3]_x
Mono == [][x' > x]_x
====
