---- MODULE q47 ----
EXTENDS Naturals
F == \E x \in Nat : \A y \in Nat : LET z == x + y IN \E w \in {z} : TRUE
====
