---- MODULE annotation_domain1 ----
EXTENDS Naturals
VARIABLE
  \* @type: 0..30;
  x
Init == x = 0
Next == x' = x + 1
P == x # 31
====
