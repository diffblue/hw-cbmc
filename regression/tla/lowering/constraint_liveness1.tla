---- MODULE constraint_liveness1 ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 4 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Reach == <>(x = 10)
Below == <>[](x <= 3)
Bound == x <= 3
====
