---- MODULE expr1 ----
x == [f EXCEPT ![1] = 2, !.a = 3, ![1, 2].b[3] = @]
====
