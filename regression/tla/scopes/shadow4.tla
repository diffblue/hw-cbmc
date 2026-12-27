---- MODULE shadow4 ----
EXTENDS Naturals
ASSUME \E x \in {1} : \E <<y, x>> \in {<<1, 2>>} : x = y
====
