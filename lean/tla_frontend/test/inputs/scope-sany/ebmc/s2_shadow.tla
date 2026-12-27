---- MODULE s2_shadow ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x
Inv == \A x \in {1} : x = 1
====
