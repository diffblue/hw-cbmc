---- MODULE incomparable3 ----
EXTENDS Naturals, TLC
CONSTANT M
ASSUME {M, 1} # {} /\ {M, "a"} # {} /\ {<<1, 2>>, <<1>>} # {}
ASSUME {{1}, {"a"}} # {}
====
