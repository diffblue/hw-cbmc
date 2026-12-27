---- MODULE temporal_inv1 ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Live == <>(x = 0)
Spec == Init /\ [][Next]_x
====
