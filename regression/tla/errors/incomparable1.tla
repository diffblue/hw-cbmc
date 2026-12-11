---- MODULE incomparable1 ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
\* TLC sorts the elements of a set, and cannot compare 1 with "a"
S == IF x = 2 THEN {1, "a"} ELSE {1, 2}
Inv == S # {}
====
