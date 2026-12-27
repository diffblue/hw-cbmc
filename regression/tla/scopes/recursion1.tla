---- MODULE recursion1 ----
EXTENDS Naturals
Op(n) == IF n = 0 THEN 0 ELSE Op(n - 1)
ASSUME Op(3) = 0
====
