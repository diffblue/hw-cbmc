---- MODULE s1_dupdef ----
EXTENDS Naturals
VARIABLE x
A == 1
A == 2
Init == x = A
Next == x' = x
Inv == x = 1
====
