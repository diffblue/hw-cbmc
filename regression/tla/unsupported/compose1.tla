---- MODULE compose1 ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == (x' = x + 1) \cdot (x' = x + 1)

Spec == Init /\ [][Next]_x
====
