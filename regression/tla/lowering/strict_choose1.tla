---- MODULE strict_choose1 ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == /\ x' = (x + 1) % 3
        /\ y' = CHOOSE i \in 0..3 : i > x
\* valid in TLA+: they hold for every choice function, as the two CHOOSE
\* in Same choose from the same set {1, 2}
Same == (CHOOSE i \in 1..3 : i < 3) = (CHOOSE i \in 0..2 : i > 0)
Above == [][y' > x]_<<x, y>>
\* TLC chooses the least integer; TLA+ does not say which
Least == (CHOOSE i \in {1, 2} : TRUE) = 1
====
