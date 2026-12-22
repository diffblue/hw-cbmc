---- MODULE instance4 ----
EXTENDS Naturals
VARIABLE x
R == INSTANCE instance4_base
Init == x = 0
Next == x' = 1 - x
\* a subscript that refers to a definition of an instance
Spec == Init /\ [][Next]_R!vars /\ WF_R!vars(Next)
Inv == x \in {0, 1}
Live == []<>(x = 1)
Box == [][x' # x]_R!vars
====
