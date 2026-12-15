---- MODULE bullets2 ----
VARIABLES x, y
\* B is left of the column of A's bullets and ends the list.  In C, the
\* second /\ is right of the first bullet, so it is an infix /\.
A == /\ \/ x
        \/ y
     /\ x
   B == 1
C == /\ x
       /\ y
     /\ x
====
