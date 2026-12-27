---- MODULE domain_exit2 ----
EXTENDS Naturals
VARIABLE x
TypeOK == x \subseteq {1, 2}
Init == x = {1}
\* the step to {3} leaves the domain of x that TypeOK gives
Next == x' = (x \cup {3}) \ {1}
NonEmpty == x # {}
====
