---- MODULE action_constraint1 ----
VARIABLE x
Init == x = TRUE
Next == x' = ~x
Spec == Init /\ [][Next]_x
AC == x' = x
====
