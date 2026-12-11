---- MODULE domain_invariant2 ----
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..30
Init == x = 0
Next == x' = x + 1
P == x # 31
====
