---- MODULE instance_level1_N ----
CONSTANT c
VARIABLE u
\* valid in this module: a constant does not change
F == [][c' = c]_c
G == u = u
====
