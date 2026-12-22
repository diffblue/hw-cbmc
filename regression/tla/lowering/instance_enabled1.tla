---- MODULE instance_enabled1 ----
EXTENDS Naturals
VARIABLE z
\* Inside ENABLED of the instance, the primed variables u and v are
\* bound by ENABLED; only their unprimed occurrences are replaced by z
\* (Specifying Systems, section 17.8).  F, C, L, G and H are valid in
\* instance_enabled1_N, so I!F, I!C, I!L, I!G and I!H are valid here.
\* With the substitution copied into ENABLED, they would all be FALSE,
\* e.g., I!F would be ENABLED (z' = 0 /\ z' = 1).
I == INSTANCE instance_enabled1_N WITH u <- z, v <- z
Init == z = 0
Next == z' = 1 - z
InvF == I!F
InvC == I!C
InvL == I!L
InvG == I!G
InvH == I!H
\* ENABLED in this module of the instance's action:
\* ENABLED (z' = z /\ z' = 1 - z), which is FALSE
InvBA == ~I!B(I!A)
InvEA == ~ENABLED I!A
Bad == ~I!F
====
