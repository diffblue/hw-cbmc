---- MODULE theorem_assume1 ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == x \in {0, 1}
THEOREM Plain == \A n \in Nat : n >= 0
THEOREM Structured == ASSUME NEW n \in Nat PROVE n >= 0
LEMMA ASSUME NEW S, NEW P(_),
             ASSUME NEW y \in S PROVE P(y)
      PROVE \A y \in S : P(y)
COROLLARY Inv
====
