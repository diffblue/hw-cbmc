---- MODULE u08_case ----
EXTENDS Naturals
A(p) == CASE p = 1 -> 2 [] p = 2 -> 3 [] OTHER -> q
====
