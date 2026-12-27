---- MODULE substitution5 ----
EXTENDS Naturals
VARIABLE x
CONSTANT K
M == INSTANCE substitution5_mid
Init == x = 0
Next == x' = x
Inv == M!J!KOp = 6
====
