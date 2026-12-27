---- MODULE constraint_error1 ----
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..4
Init == x = 0
Bound == x < 4
Next == x' = x + 1
====
