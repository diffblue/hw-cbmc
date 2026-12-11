---- MODULE domain1 ----
EXTENDS Naturals
VARIABLE x
f == [i \in 0..2 |-> i * 10]
Init == x = 0
Next == x' = f[x] \div 10 + 1
Spec == Init /\ [][Next]_x
====
