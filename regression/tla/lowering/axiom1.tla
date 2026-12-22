---- MODULE axiom1 ----
EXTENDS Naturals
CONSTANT N
\* false for N = 3; TLC does not check an AXIOM
AXIOM N > 5
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == x \in 0..1
====
