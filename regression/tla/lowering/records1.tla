---- MODULE records1 ----
EXTENDS Integers
VARIABLES r, f
TypeOK == /\ r \in [pos : -2..2, dir : {"left", "right"}]
          /\ f \in [{1, 2} -> BOOLEAN]
Init == /\ r = [pos |-> 0, dir |-> "left"]
        /\ f = [i \in {1, 2} |-> FALSE]
Move == IF r.dir = "left"
          THEN IF r.pos = -2 THEN r' = [r EXCEPT !.dir = "right"]
               ELSE r' = [r EXCEPT !.pos = @ - 1]
          ELSE IF r.pos = 2 THEN r' = [r EXCEPT !.dir = "left"]
               ELSE r' = [r EXCEPT !.pos = @ + 1]
Next == /\ Move
        /\ f' = [f EXCEPT ![1] = r'.pos = 2, ![2] = ~@]
Spec == Init /\ [][Next]_<<r, f>>
NotRight == ~f[1]
====
