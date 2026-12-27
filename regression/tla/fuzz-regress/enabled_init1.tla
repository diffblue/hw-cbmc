---- MODULE enabled_init1 ----
EXTENDS Naturals
VARIABLE x
Init == x = CHOOSE i \in 1..5 : i > 2
Next == x < 5 /\ x' = CHOOSE i \in 1..5 : i > x
Spec ==ENABLED Init /\ [][Next]_x
Inv == x # 4
====
