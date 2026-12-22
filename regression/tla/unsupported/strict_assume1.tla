---- MODULE strict_assume1 ----
CONSTANT Proc
Leader == CHOOSE p \in Proc : TRUE
\* with --tla-strict, the assumption constrains the choice
ASSUME Leader \in Proc
VARIABLE x
Init == x = Leader
Next == UNCHANGED x
====
