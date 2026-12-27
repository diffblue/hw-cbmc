---- MODULE u04_except ----
EXTENDS Naturals
VARIABLE f
A == [f EXCEPT ![1] = @ + 1, !.a = g]
====
