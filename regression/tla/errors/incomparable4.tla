---- MODULE incomparable4 ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
\* TLC compares sets of different sizes even when their elements cannot
\* be compared (Specifying Systems, section 14.7.2, rule 3)
Inv1 == {1} # {"a", "b"} /\ {1, 2} # {"a"}
Inv2 == {x} # {"a", "b"}
Inv3 == {{1}, {"a", "b"}} # {}
Bad == {x} = {"a", "b"} \/ x < 1
\* sets of the same size are compared element by element: an error
Inv4 == x < 2 \/ {x, 5} # {"a", "b"}
====
