---- MODULE L5 ----
EXTENDS Naturals
VARIABLE x
CONSTANT K
INSTANCE MidU
Init == x = 0
Next == x' = x
Inv == KOp = 8
====
