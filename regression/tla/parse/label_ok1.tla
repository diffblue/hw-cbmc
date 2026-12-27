---- MODULE label_ok1 ----
EXTENDS Naturals
VARIABLE x
A == l :: x + 1
B == 1 + l :: x * 2
C == (l :: x) + 1
D == /\ l :: x = 1
     /\ m :: x = 2
E == {1} \X l :: {2} \X {3}
F == 2 * l :: m :: x + 1
G == ~ l :: x = 1
H == 1 + l :: (x + 1) * 2
====
