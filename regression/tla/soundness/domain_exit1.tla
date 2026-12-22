---- MODULE domain_exit1 ----
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..3
Init == x = 3
\* the step to 8 leaves the domain of x that TypeOK gives
Next == x' = x + 5
NonZero == x # 0
====
