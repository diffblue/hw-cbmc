---- MODULE instance2_mid ----
EXTENDS Naturals
VARIABLES x, y
I == INSTANCE instance2_inner WITH a <- x, b <- y + 1
Init == I!Init /\ y = 5
Next == I!Next /\ UNCHANGED y
Ok == I!Bound
====
