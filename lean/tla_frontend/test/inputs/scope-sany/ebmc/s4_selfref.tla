---- MODULE s4_selfref ----
EXTENDS Naturals
VARIABLE x
Op(n) == IF n = 0 THEN 0 ELSE Op(n - 1)
Init == x = Op(3)
Next == x' = x
Inv == x = 0
====
