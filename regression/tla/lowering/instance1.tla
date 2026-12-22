---- MODULE instance1 ----
EXTENDS Naturals
VARIABLE n

C == INSTANCE instance1_base WITH c <- n, Max <- 5

Init == C!Init
Next == C!Next
Inv == C!Inv /\ C!Double < 10
====
