---- MODULE lexical1 ----
(* comments (* nest *) *)
VARIABLES x \* line comment
A == \b101 + \o17 + \hFF + 0
B == "a\"b\\c"
C == x \in {1} \ {2}
D == [][x' = x]_x /\ [](<<x' = x>>_<<x>>)
E == lbl:: x
G == ∀ i ∈ {1} : i ≠ 2
====
