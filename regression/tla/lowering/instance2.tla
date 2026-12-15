---- MODULE instance2 ----
EXTENDS Naturals
VARIABLES p, q
M == INSTANCE instance2_mid WITH x <- p, y <- q
Init == p = 0 /\ q = 5
Next == p' = (p + 1) % 3 /\ q' = q
Inv1 == M!Ok
====
