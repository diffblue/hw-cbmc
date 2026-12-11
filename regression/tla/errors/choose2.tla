---- MODULE choose2 ----
VARIABLE x
Colors == {"red", "green", "blue"}
Init == x = "red"
Next == x' = CHOOSE c \in Colors : c # x
Spec == Init /\ [][Next]_x
====
