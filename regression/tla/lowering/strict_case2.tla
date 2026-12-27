---- MODULE strict_case2 ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
\* at x = 0, both arms apply, with the values TRUE and FALSE
E == CASE x = 0 -> x = 0 [] x \in {0, 1} -> x = 1
\* valid: the choice between FALSE and TRUE is the same in both
Shared == E = (x = 1 \/ CHOOSE b \in BOOLEAN : TRUE)
\* not valid: the choice may be FALSE
First == x = 0 => E
====
