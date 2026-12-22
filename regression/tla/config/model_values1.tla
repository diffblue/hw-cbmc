---- MODULE model_values1 ----
EXTENDS TLC
CONSTANTS Proc, Leader, None
Sym == Permutations(Proc)
VARIABLE owner
Init == owner = None
Next == \/ owner = None /\ \E p \in Proc : owner' = p
        \/ owner # None /\ owner' = None
Spec == Init /\ [][Next]_owner
NotLeader == owner # Leader
TypeOK == owner \in Proc \cup {None}
====
