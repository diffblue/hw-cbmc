---- MODULE recfun1 ----
EXTENDS Naturals
VARIABLE x
fact[n \in 0..5] == IF n = 0 THEN 1 ELSE n * fact[n - 1]
Init == x = fact[3]
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
====
