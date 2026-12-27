---- MODULE error_gating3 ----
EXTENDS Naturals
VARIABLE x
f == [i \in 0..1 |-> 0]
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Inv1 == x < 2 \/ f[x] = 0
Live == <>(x = 3) => FALSE
Live2 == <>(x = 1) => FALSE
====
