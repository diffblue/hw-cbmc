---- MODULE t09_binders ----
EXTENDS Naturals
S == {1}
A == \A x \in S, y \in {x} : x = y
B == {x \in S : x > 0} \cup {x + 1 : x \in S}
C == [x \in S |-> x] = [y \in S |-> CHOOSE z \in S : z = y]
D == LET f[n \in S] == f[n] g(p) == p + h IN g(1)
====
