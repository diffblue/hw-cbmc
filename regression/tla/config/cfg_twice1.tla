---- MODULE cfg_twice1 ----
EXTENDS Naturals
VARIABLE x
Init1 == x = 0
Init2 == x = 5
Next == x' = x
Inv == x = 0
====
