---- MODULE shadow3 ----
EXTENDS Naturals
VARIABLE v
F == LET v == 1 IN v
ASSUME F = 1
====
