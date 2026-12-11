---- MODULE exists_shortcut1 ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = x
Inv == \E i \in 0..1 : (i = 0 /\ x = 0) \/ (i = 1 /\ Assert(x # 0, "boom"))
====
