---- MODULE ic3_property_abort1 ----
EXTENDS Naturals
VARIABLE x
vars == x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_vars
Live == <>(x = 2)
====
