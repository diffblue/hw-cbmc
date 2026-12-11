---- MODULE init_choice1 ----
EXTENDS Naturals
VARIABLES x, y
Init == x \in 1..3 /\ y = x * 2
Next == UNCHANGED <<x, y>>
Spec == Init /\ [][Next]_<<x, y>>
NotFour == y # 4
====
