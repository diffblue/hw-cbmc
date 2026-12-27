---- MODULE Base ----
EXTENDS Naturals
CONSTANT N
VARIABLE b
LOCAL Hidden == 1
Pub == N + 1
ASSUME BaseAx == N > 0
LOCAL INSTANCE Sequences
INSTANCE FiniteSets
Ni == INSTANCE Inner
LOCAL Ln == INSTANCE Inner
====
