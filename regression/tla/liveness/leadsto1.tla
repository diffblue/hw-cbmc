---- MODULE leadsto1 ----
EXTENDS Naturals
CONSTANT N
VARIABLES pc
Init == pc = [p \in 1..N |-> "idle"]
Request(p) == pc[p] = "idle" /\ pc' = [pc EXCEPT ![p] = "wait"]
Enter(p) == pc[p] = "wait" /\ \A q \in 1..N : pc[q] # "cs"
            /\ pc' = [pc EXCEPT ![p] = "cs"]
Exit(p) == pc[p] = "cs" /\ pc' = [pc EXCEPT ![p] = "idle"]
Next == \E p \in 1..N : Request(p) \/ Enter(p) \/ Exit(p)
Spec == Init /\ [][Next]_pc /\ \A p \in 1..N : WF_pc(Exit(p)) /\ SF_pc(Enter(p))
Mutex == \A p, q \in 1..N : p # q => ~(pc[p] = "cs" /\ pc[q] = "cs")
Progress == \A p \in 1..N : pc[p] = "wait" ~> pc[p] = "cs"
NoStarvationWithoutFairness == \A p \in 1..N : pc[p] = "idle" ~> pc[p] = "wait"
Monotone == [][\A p \in 1..N : pc[p] = "cs" => pc'[p] # "wait"]_pc
====
