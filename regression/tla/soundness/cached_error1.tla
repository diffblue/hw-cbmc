---- MODULE cached_error1 ----
EXTENDS Naturals
VARIABLE x
D == 10 \div 0
Init == x = D
Next == x' = x
Inv == x = 0
====
