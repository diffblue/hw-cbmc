---- MODULE recursion2 ----
EXTENDS Naturals
F == LET G(n) == IF n = 0 THEN 0 ELSE G(n - 1) IN G(2)
ASSUME F = 0
====
