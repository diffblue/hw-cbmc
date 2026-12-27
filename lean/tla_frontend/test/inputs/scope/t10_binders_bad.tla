---- MODULE t10_binders_bad ----
EXTENDS Naturals
S == {1}
A == \A x \in {y}, y \in S : x = y
====
