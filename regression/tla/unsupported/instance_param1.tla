---- MODULE instance_param1 ----
EXTENDS Naturals
VARIABLE x
N(a) == INSTANCE instance_param1 WITH x <- a
Init == x = 0
Next == x' = x
Spec == Init /\ [][Next]_x
====
