---- MODULE L1 ----
EXTENDS Naturals
VARIABLE x
iv == 5
INSTANCE Inner
Init == x = 0
Next == x' = x
Inv == InnerOp = 6
====
