---- MODULE s5_inst ----
EXTENDS Naturals
VARIABLE x
INSTANCE Inner
Init == x = 0
Next == x' = x
Inv == InnerOp = 1
====
