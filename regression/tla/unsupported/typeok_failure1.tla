---- MODULE typeok_failure1 ----
EXTENDS Naturals
VARIABLE y
\* the domain of SUBSET SUBSET (1..20) is too large to represent
TypeOK == y \in SUBSET SUBSET (1..20)
Init == TRUE
Next == UNCHANGED y
====
