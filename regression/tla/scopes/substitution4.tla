---- MODULE substitution4 ----
EXTENDS Naturals
VARIABLE iv
INSTANCE substitution_inner
Init == iv = 0
Next == iv' = (iv + 1) % 3
Inv == InnerOp = iv + 1
====
