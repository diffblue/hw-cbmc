---- MODULE instance_enabled1_N ----
EXTENDS Naturals
VARIABLES u, v
A == u' = u /\ v' = 1 - v
F == ENABLED (u' = 0 /\ v' = 1)
B(d) == ENABLED d
C == B(A)
L == LET A2 == u' = u /\ v' = 1 - v IN ENABLED A2
P == INSTANCE instance_enabled1_P WITH p <- u
G == P!EnQ
H == P!Gp(A)
====
