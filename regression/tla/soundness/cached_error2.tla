---- MODULE cached_error2 ----
EXTENDS Naturals
VARIABLE x
D == CHOOSE i \in 1..3 : i > 5
Init == x = D
Next == x' = x
Inv == x = FALSE
====
