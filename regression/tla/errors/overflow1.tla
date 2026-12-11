---- MODULE overflow1 ----
EXTENDS Integers
VARIABLE x
Init == x = 1
Next == x' = x * 2
Spec == Init /\ [][Next]_x
====
