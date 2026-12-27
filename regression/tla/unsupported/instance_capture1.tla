---- MODULE instance_capture1 ----
EXTENDS Naturals
VARIABLE p
B == INSTANCE instance_capture1_base WITH v <- p
Init == B!Init
Next == B!Next
Inv == B!Inv
====
