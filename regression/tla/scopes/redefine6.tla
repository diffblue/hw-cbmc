---- MODULE redefine6 ----
EXTENDS Naturals, redefine6_left, redefine6_right
VARIABLE x
Init == x = XD
Next == x' = x
Inv == x = 1
====
