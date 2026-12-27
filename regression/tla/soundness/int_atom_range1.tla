---- MODULE int_atom_range1 ----
EXTENDS Integers
CONSTANT e
VARIABLES loc, n
\* loc is an integer or a model value (IF below), so its integers are
\* represented as atoms; `loc \in 1..2` must convert them back
Init == loc = 1 /\ n = 0
Next == \/ /\ loc \in 1..2
           /\ n' = 1
           /\ UNCHANGED loc
        \/ /\ loc' = IF loc = 1 THEN e ELSE loc
           /\ UNCHANGED n
Small == n < 1
InNat == loc \in Nat \/ loc = e
InInt == loc \in Int \/ loc = e
====
