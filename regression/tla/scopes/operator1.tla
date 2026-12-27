---- MODULE operator1 ----
EXTENDS FiniteSets
\* + is defined by Naturals; FiniteSets does not export it
ASSUME Cardinality({1}) + 1 = 2
====
