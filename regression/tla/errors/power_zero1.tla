---- MODULE power_zero1 ----
EXTENDS Naturals
VARIABLE x
Init == x = 1
Next == x > 0 /\ x' = x - 1
Inv == x ^ 0 = 1
====
