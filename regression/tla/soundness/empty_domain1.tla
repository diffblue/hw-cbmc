---- MODULE empty_domain1 ----
EXTENDS Naturals
VARIABLES x, y
TypeOK == x \in {v \in 0..3 : v > 5}
Init == /\ y \in 0..2
        /\ IF y = 0 THEN x = 0 ELSE IF y = 1 THEN x = 1 ELSE x = 2
Next == UNCHANGED <<x, y>>
Inv == x = 7
====
