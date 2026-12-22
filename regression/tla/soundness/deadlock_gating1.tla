---- MODULE deadlock_gating1 ----
EXTENDS Naturals
VARIABLE x
f == [i \in 0..1 |-> 0]
Init == x = 0
\* TLC reports the error in Next at x = 2, not a deadlock
Next == x < 3 /\ f[x] = 0 /\ x' = x + 1
====
