---- MODULE u05_let_fn ----
EXTENDS Naturals
A == LET f[n \in 0..3] == IF n = 0 THEN 0 ELSE f[n - 1] + k IN f[3]
====
