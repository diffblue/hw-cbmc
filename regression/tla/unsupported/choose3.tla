---- MODULE choose3 ----
EXTENDS Naturals
VARIABLE x
Init == x = CHOOSE i \in Nat : i > 3
Next == UNCHANGED x

Spec == Init /\ [][Next]_x
====
