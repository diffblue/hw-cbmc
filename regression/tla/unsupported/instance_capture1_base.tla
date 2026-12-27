---- MODULE instance_capture1_base ----
EXTENDS Naturals
VARIABLE v
Init == v = 0
Next == v' = v
Inv == \A p \in 0..1 : v # p + 5
====
