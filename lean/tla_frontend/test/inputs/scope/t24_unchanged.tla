---- MODULE t24_unchanged ----
VARIABLE x
A == UNCHANGED x /\ x' = x /\ [][x' = x]_x /\ WF_x(x' = x) /\ ENABLED x
B == x \subseteq y
====
