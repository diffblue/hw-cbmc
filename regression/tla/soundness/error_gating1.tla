---- MODULE error_gating1 ----
EXTENDS Naturals
VARIABLE x
f == [i \in 0..1 |-> 0]
Init == x = 0
Next == x < 3 /\ x' = x + 1
\* x = 2 is outside DOMAIN f
Inv1 == f[x] = 0
Inv2 == x < 2
Inv3 == x < 3
====
