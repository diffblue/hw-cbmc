---- MODULE incomparable2 ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
\* TLC compares the domains {"a"} and {1}
Inv == x < 2 \/ [a |-> x] # <<x>>
Inv2 == {<<x>>, <<x, x>>} # {} /\ [a |-> x] # [b |-> x] /\ <<>> # [a |-> x]
====
