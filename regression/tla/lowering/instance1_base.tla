---- MODULE instance1_base ----
EXTENDS Naturals
CONSTANT Max
VARIABLE c

Init == c = 0
Next == c' = (c + 1) % Max
Inv == c < Max
Double == c * 2
Spec == Init /\ [][Next]_c
====
