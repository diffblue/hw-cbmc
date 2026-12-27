---- MODULE instance_fairness1_H ----
EXTENDS Naturals
VARIABLE h
HNext == h' = h + 1
HSpec == h = 0 /\ [][HNext]_h /\ WF_h(HNext)
====
