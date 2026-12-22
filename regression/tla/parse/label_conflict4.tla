---- MODULE label_conflict4 ----
EXTENDS Naturals
VARIABLE x
A == /\ x = 1
     /\ x = l :: 1 /\ TRUE
====
