---- MODULE forward2 ----
EXTENDS Naturals
Inv == x \in 0..1
VARIABLE x
Init == x = 0
Next == x' = 1 - x
====
