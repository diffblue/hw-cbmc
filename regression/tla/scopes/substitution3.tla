---- MODULE substitution3 ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE substitution_inner WITH iv <- x, iv <- 1
ASSUME TRUE
====
