---- MODULE overflow2 ----
EXTENDS Integers
VARIABLE x
Init == x = 46341
\* 46341 * 46341 is larger than 2^31 - 1, TLC's largest integer
Next == x < 50000 /\ x' = x * x
====
