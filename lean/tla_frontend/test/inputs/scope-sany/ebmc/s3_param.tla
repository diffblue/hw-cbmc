---- MODULE s3_param ----
EXTENDS Naturals
VARIABLE x
y == 5
F(y) == y + 1
Init == x = F(1)
Next == x' = x
Inv == x = 2
====
