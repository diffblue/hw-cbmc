---- MODULE t23_fn_bound ----
EXTENDS Naturals
f[n \in Nat, m \in 0..n] == n + m
g[n \in 0..q] == n
====
