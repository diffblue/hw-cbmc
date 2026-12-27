---- MODULE strict_case3 ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
\* at x = 0, both arms apply
Next == CASE x = 0 -> x' = 1
          [] x = 0 -> x' = 2
          [] x # 0 -> UNCHANGED x
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Live == <>(x = 1)
NotTwo == x # 2
====
