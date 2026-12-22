---- MODULE instance2_inner ----
EXTENDS Naturals
VARIABLES a, b
Init == a = 0 /\ b = 0
Step == a' = (a + 1) % 3 /\ UNCHANGED b
Next == Step
Sum == a + b
Bound == Sum <= 8
====
