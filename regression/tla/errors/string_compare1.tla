---- MODULE string_compare1 ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x
Inv == x # "a"
====
