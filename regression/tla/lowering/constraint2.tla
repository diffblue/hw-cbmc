---- MODULE constraint2 ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Spec == Init /\ [][Next]_x
Small == x <= 3
Inv == x <= 3
====
