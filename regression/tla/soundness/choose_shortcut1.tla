---- MODULE choose_shortcut1 ----
EXTENDS Naturals
VARIABLE x
Init == x \in 0..1
Next == x' = x
Inv == (CHOOSE i \in 0..2 : i = x \/ 10 \div (i - 1) = 10) <= 1
====
