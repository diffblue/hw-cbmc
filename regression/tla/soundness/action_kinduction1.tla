---- MODULE action_kinduction1 ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 4
TypeOK == x \in 0..3
Step == [][x' = (x + 1) % 4]_x
====
