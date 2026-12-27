---- MODULE L2 ----
EXTENDS Naturals
VARIABLE x
iv == x + 3
I == INSTANCE Inner
Init == x = 0
Next == x' = x + 1
Inv == I!InnerOp = x + 4
====
