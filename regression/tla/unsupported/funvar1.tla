---- MODULE funvar1 ----
EXTENDS Naturals
VARIABLE x
Init == x = [i \in 1..2 |-> 0]
Next == x' = [i \in 1..x[1] + 1 |-> 0]
Spec == Init /\ [][Next]_x
====
