---- MODULE instance_enabled1_P ----
EXTENDS Naturals
VARIABLE p
Q == p' = p + 1
EnQ == ENABLED Q
Gp(d) == ENABLED d
====
