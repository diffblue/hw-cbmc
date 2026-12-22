---- MODULE unbounded1 ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \E i : x' = i

Spec == Init /\ [][Next]_x
====
