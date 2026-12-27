---- MODULE t16_selfref ----
EXTENDS Naturals
Op(n) == IF n = 0 THEN 0 ELSE Op(n - 1)
====
