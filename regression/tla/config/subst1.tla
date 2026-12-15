---- MODULE subst1 ----
EXTENDS Naturals
CONSTANT Limit
VARIABLE x
MCLimit == 2 + 1
Init == x = 0
Next == x < Limit /\ x' = x + 1
Spec == Init /\ [][Next]_x
Inv == x <= 2
====
