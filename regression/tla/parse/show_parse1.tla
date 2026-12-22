---- MODULE show_parse1 ----
EXTENDS Naturals
VARIABLES x, y
A == /\ x = 1
     /\ \/ y = 2
        \/ y = 3
     /\ x' = x + 1
B == /\ x = 1 /\ y = 2
     /\ \E i \in 1..3 : x' = i
        /\ y' = y
C == x + y - 1 * 2 ^ 3
D == ~ x = 1 => y = 2 <=> TRUE
E == [][A]_<<x, y>> /\ WF_x(A) /\ SF_<<x>>(B)
F == [f EXCEPT ![1] = @ + 1, !.a[2] = 3]
G == {i \in 1..3 : i > 1} \cup {i * 2 : i \in 1..3} \cup {1, 2}
H == [a |-> 1, b |-> {}] \in [a : Nat, b : SUBSET Nat]
I == [i \in 1..3, j \in 1..2 |-> i + j] \in [(1..3) \X (1..2) -> Nat]
J == CASE x = 1 -> 2 [] x = 2 -> 3 [] OTHER -> 4
K == LET z == x + 1
         w(a) == a * 2
     IN w(z)
L(a, b) == IF a THEN b ELSE ~b
a \prec b == a < b
====
