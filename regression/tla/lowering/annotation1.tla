---- MODULE annotation1 ----
EXTENDS Naturals
VARIABLES
  \* @type: 0..7;
  x,
  \* @type: Int;
  y
Init == x = 0 /\ y = 0
Next == x' = x + 1 /\ y' = y
Spec == Init /\ [][Next]_<<x, y>>
====
