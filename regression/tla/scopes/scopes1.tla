---- MODULE scopes1 ----
\* + comes from scopes1_base, which extends Naturals
EXTENDS scopes1_base, FiniteSets, TLC
R == INSTANCE scopes1_inst WITH z <- c
\* the standard Sequences operators can be defined when not extended
Head(t) == t[1]
a ++ b == a + b
ASSUME Positive == N > 0
Init == c = 0
Next ==
  LET d == Inc(0)
      e == d ++ 0
  IN /\ \E k \in {e} : c' = (c + k) % N
     /\ \A <<p, q>> \in {<<1, 2>>} : p < q
     /\ {y \in {1} : y > 0} = {w + 0 : w \in {1}}
     /\ [i \in {1} |-> i][1] = Head(<<1>>)
     /\ [[f |-> 1] EXCEPT !.f = @ + 1].f = 2
     /\ (CHOOSE m \in {1} : TRUE) = 1
     /\ Positive
     /\ R!Double >= 0
Inv == c \in 0..N /\ Cardinality({c}) = 1
====
