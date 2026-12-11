---- MODULE instance_standard1 ----
EXTENDS Naturals
VARIABLE x
N == INSTANCE Naturals
Init == x = 0
Next == x' = N!Nat
Spec == Init /\ [][Next]_x
====
