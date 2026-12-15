---- MODULE L6 ----
EXTENDS Naturals
VARIABLE x
K == 5
INSTANCE InnerK
Init == x = 0
Next == x' = x
Inv == KOp = 6
====
