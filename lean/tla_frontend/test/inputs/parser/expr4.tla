---- MODULE expr4 ----
x == {x \in S : x > 1} \cup {<<a, b>> \in S : a} \cup {x + 1 : x \in S, <<y, z>> \in T}
====
