---- MODULE infinite1 ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \E i \in Nat : x' = i

Spec == Init /\ [][Next]_x
====
