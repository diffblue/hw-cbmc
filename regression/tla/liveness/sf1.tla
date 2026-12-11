---- MODULE sf1 ----
\* A is enabled infinitely often, but not continuously: WF does not
\* force it, SF does.
VARIABLES b, done
vars == <<b, done>>
Init == b = FALSE /\ done = FALSE
Toggle == b' = ~b /\ UNCHANGED done
A == b /\ done' = TRUE /\ UNCHANGED b
Weak == Init /\ [][Toggle \/ A]_vars /\ WF_vars(Toggle) /\ WF_vars(A)
Strong == Init /\ [][Toggle \/ A]_vars /\ WF_vars(Toggle) /\ SF_vars(A)
Done == <>done
====
