---- MODULE scopes1_base ----
EXTENDS Naturals
CONSTANT N
VARIABLE c
LOCAL Hidden == 1
Inc(v) == v + Hidden
====
