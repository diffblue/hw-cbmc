---- MODULE sets1 ----
EXTENDS Naturals, FiniteSets
CONSTANT Proc
VARIABLES done, count
TypeOK == /\ done \subseteq Proc
          /\ count \in 0..10
Init == done = {} /\ count = 0
Finish(p) == /\ p \notin done
             /\ done' = done \cup {p}
             /\ count' = count + 1
Reset == done = Proc /\ done' = {} /\ UNCHANGED count
Next == (\E p \in Proc : Finish(p)) \/ Reset
Spec == Init /\ [][Next]_<<done, count>>
CountOK == Cardinality(done) <= count
Bounded == count < 5
====
