---- MODULE domain_invariant1 ----
EXTENDS Naturals
VARIABLE x
Inv == x \in 0..3
Init == x = 0
Next == x' = x + 1
====
