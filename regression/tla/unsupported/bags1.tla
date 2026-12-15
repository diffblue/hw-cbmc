---- MODULE bags1 ----
EXTENDS Bags
VARIABLE x
Init == x = 0
Next == UNCHANGED x

Spec == Init /\ [][Next]_x
====
