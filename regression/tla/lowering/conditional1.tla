---- MODULE conditional1 ----
EXTENDS Naturals
CONSTANT Undefined
VARIABLES d, f

Init == d = Undefined /\ f = [x |-> Undefined]
Next == /\ d' = IF d = Undefined THEN 2 ELSE Undefined
        /\ f' = [f EXCEPT !.x = IF d = Undefined THEN 3 ELSE Undefined]

Inv1 == d \in {Undefined, 2}
Inv2 == f.x \in {Undefined, 3}
Inv3 == d # Undefined => d + 1 = 3
Bad == d # 2
====
