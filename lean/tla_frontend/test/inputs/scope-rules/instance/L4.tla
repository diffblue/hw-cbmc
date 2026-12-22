---- MODULE L4 ----
EXTENDS Naturals
VARIABLE x
CONSTANT K
M == INSTANCE MidU
Init == x = 0
Next == x' = x
Inv == M!KOp = 8
====
