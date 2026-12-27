---- MODULE instance_level1 ----
EXTENDS Naturals
VARIABLE z
\* instance_level1_N has a VARIABLE, so its constant c must be
\* substituted by a constant expression (Specifying Systems, section
\* 17.5.5); with c <- z, I!F would be [][z' = z]_z, which is not valid
I == INSTANCE instance_level1_N WITH c <- z, u <- z
Init == z = 0
Next == z' = 1 - z
Spec == Init /\ [][Next]_z
P == I!F
====
