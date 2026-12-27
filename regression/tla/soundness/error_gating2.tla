---- MODULE error_gating2 ----
EXTENDS Integers
VARIABLE x
Init == x \in -7..7
Next == UNCHANGED x
\* valid for the integers; x + 1 overflows at --tla-int-width 4
LeSucc == x <= x + 1
Small == x < 7
====
