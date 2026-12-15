---- MODULE s6_redef_user ----
EXTENDS Naturals, P
VARIABLE x
Pub == 3
Init == x = Pub
Next == x' = x
Inv == x = 3
====
