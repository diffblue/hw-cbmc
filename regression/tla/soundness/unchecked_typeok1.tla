---- MODULE unchecked_typeok1 ----
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..2
Init == x = 0
Next == x' = (x + 1) % 4
====
