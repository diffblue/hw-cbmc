---- MODULE nat_override1 ----
EXTENDS Naturals
VARIABLE x
Bound == 0..2
Init == x = 0
Next == x' = 1 - x
Inv == 5 \notin Nat
====
