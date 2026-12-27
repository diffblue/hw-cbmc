---- MODULE init_filter1 ----
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..3
Init == x \in 0..10 /\ x < 4
Next == x' = x
====
