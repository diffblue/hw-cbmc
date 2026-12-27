---- MODULE strict_choose2 ----
CONSTANT Proc
VARIABLE leader
Init == leader = CHOOSE p \in Proc : TRUE
Next == UNCHANGED leader
\* valid in TLA+
InProc == leader \in Proc
\* not valid: another choice function chooses p2
IsP1 == leader = "p1"
====
