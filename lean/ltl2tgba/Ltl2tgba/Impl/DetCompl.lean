/-
Module: Implementation — complement of a candidate, for inclusion checks

`complD C` accepts every word that `C` rejects (`Proof/DetCompl.lean`),
for any `C` whose start state and edge destinations exist (`closed`).
Hence emptiness of the product of `A` with `complD C`, checked by the
existing emptiness check (`Impl/Empty.lean`), shows `L(A) ⊆ L(C)`, with
one acceptance set and no simulation.

`complD C` has `k + 2` copies of each state of `C` (`k` = `C.numSets`):
copy 0 follows `C` without marks; copy `i + 1` follows only the edges of
`C` that miss set `i`, with mark 0; from copy 0 an edge that misses set
`i` may also jump to copy `i + 1`; a sink (copy `k + 1`) with a marked
loop is entered from copy 0 by a letter that no edge of the state reads.
A run of `C` that is not accepting misses some set from some position
on, and a word without any run has a path that gets stuck; in both cases
`complD C` has an accepting run.  For a deterministic `C` the converse
also holds (a word that `C` accepts has one run, which visits every set
infinitely often and never gets stuck), so the check is complete for
deterministic candidates and only sound for the others.
-/

import Ltl2tgba.Impl.Explore

namespace Ltl2tgba
namespace DetCompl

/-- Edge `e` from `q` carries no mark of set `i`. -/
def misses (C : GAut) (i q : Nat) (e : IEdge) : Bool :=
  !(e.marks.contains i) && !((C.marksOf q).contains i)

/-- Some edge of `es` reads the letter (as a label). -/
def anyLabel (es : List IEdge) : Bdd := es.foldr (fun e b => e.label.or b) .ff

/-- The number of copies. -/
def width (C : GAut) : Nat := C.numSets + 2

/-- State `q` of copy `j`. -/
def enc (C : GAut) (q j : Nat) : Nat := j + q * width C

/-- The edges of state `s` of `complD C`. -/
def outD (C : GAut) (s : Nat) : List IEdge :=
  let q := s / width C
  let j := s % width C
  if j = 0 then
    (C.out q).flatMap (fun e => ⟨enc C e.dst 0, e.label, []⟩ ::
      ((List.range C.numSets).filter (fun i => misses C i q e)).map
        (fun i => ⟨enc C e.dst (i + 1), e.label, [0]⟩)) ++
      [⟨enc C 0 (C.numSets + 1), (anyLabel (C.out q)).not, [0]⟩]
  else if j ≤ C.numSets then
    ((C.out q).filter (misses C (j - 1) q)).map fun e => ⟨enc C e.dst j, e.label, [0]⟩
  else [⟨s, .tt, [0]⟩]

/-- The automaton. -/
def complD (C : GAut) : GAut :=
  ⟨enc C C.start 0, Array.ofFn (n := C.numStates * width C) (fun s => outD C s.val), #[], 1, false⟩

/-- The start state and every destination exist. -/
def closed (C : GAut) : Bool :=
  decide (C.start < C.numStates) &&
    (List.range C.numStates).all fun q => (C.out q).all fun e => decide (e.dst < C.numStates)

end DetCompl
end Ltl2tgba
