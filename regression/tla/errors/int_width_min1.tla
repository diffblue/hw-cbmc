---- MODULE int_width_min1 ----
EXTENDS Integers
VARIABLE x
\* -8 is the least integer of 4 bits
Init == x \in -8..7
Next == UNCHANGED x
Inv == x >= -8 /\ -x = 0 - x
====
