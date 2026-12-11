---- MODULE extends1 ----
EXTENDS extends1_base
CONSTANT Max
Spec == Init /\ [][Next]_x
Inv == x <= Max
====
