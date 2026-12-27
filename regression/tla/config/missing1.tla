---- MODULE missing1 ----
CONSTANT N
VARIABLE x
Init == x = N
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
====
