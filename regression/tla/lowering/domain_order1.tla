---- MODULE domain_order1 ----
\* x is bounded by Next's guard; TypeNat gives only x \in Nat,
\* TypeRange gives the finite range 0..5.
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x < 5 /\ x' = x + 1 /\ \E k \in 0..x : y' = k
TypeNat == x \in Nat
TypeRange == x \in 0..5
====
