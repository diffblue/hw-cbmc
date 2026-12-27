---- MODULE subscript1 ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = 1 - x /\ y' = y
\* [Next]_x allows the steps that change y and leave x unchanged; TLC
\* ignores them (with a warning), so it reports no violation of InvY
Spec == Init /\ [][Next]_x
InvY == y = 0
====
