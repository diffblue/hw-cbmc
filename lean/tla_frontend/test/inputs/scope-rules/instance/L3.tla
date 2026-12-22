---- MODULE L3 ----
EXTENDS Naturals
VARIABLE x
CONSTANT K
M == INSTANCE Mid
Init == x = 0
Next == x' = x
Inv == M!J!KOp = 6
====
