---- MODULE substitution2 ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE substitution_inner WITH iv <- x, foo <- 1
ASSUME TRUE
====
