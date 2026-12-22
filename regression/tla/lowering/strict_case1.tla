---- MODULE strict_case1 ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
A == CASE TRUE -> 1 [] TRUE -> 2
B == CASE TRUE -> 2 [] TRUE -> 1
C == CHOOSE i \in {1, 2} : TRUE
\* valid: the three are the choice from {1, 2} (Specifying Systems,
\* section 16.1.4)
Same == A = B /\ B = C
\* TLC takes the first arm whose guard is true
First == A = 1
====
