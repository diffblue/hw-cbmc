/-
Module: Implementation — parity automata (`-P`, `-p`)

An automaton with parity acceptance is an `EAut` whose condition is
`AccCond.parity max odd k` over its `k` sets (`kindOf` recognises the
kind).  Every change of kind or style used here only renames colours
(`recolor`: a function of the mark list of each edge, or of each state
with state-based acceptance), and is proved to keep the language
(`Proof/Parity.lean`), as Spot's `change_parity`:

* `reverse`: colour `i` becomes `k-1-i`, which turns `min` into `max`
  and back; the style changes when `k` is even;
* `shift`: colour `i` becomes `i+1`, which changes the style; with `max`
  an edge without colour gets colour `0`;
* `colorize`: with `min`, an edge keeps only its least colour, and an
  edge without colour gets colour `k` (with `max`, between two
  `reverse`), so that every edge has exactly one colour (`-p`).

`dropAll` writes a Büchi condition whose set marks every edge on a cycle,
or a co-Büchi condition whose set marks none, as `t` with no set; ranks
that never increase along an edge and decrease along the other edges
(the numbers of the strongly connected components, checked) show that
every run eventually takes only such edges.

For `-D`, a deterministic parity automaton built without proof is checked
(`valid`): it must be deterministic and complete, its parity condition
`min`, and both inclusions must hold.  The language of a parity `min`
automaton `P` is contained in that of the Büchi automaton `chain P`, for
any `P` (`Proof/Parity.lean`): copy 0 follows `P` without marks and may
jump, on any edge, into the copy of an accepting level `c` (a colour
with the accepting parity, or `k` for runs that eventually see no
colour), which follows only the edges whose colours are at least `c` and
marks those that have colour `c` (all of them for level `k`).  The
complement of a complete deterministic `P` is `P` with the other style.
So `L(P) ⊆ L(φ)` follows from an empty product of `chain P` with the
automaton of `¬φ`, and `L(φ) ⊆ L(P)` from an empty product of the
automaton of `φ` with `chain` of the complement, both checked by the
emptiness check of `Impl/Empty.lean`.  For a deterministic `P` the
converse inclusions also hold, so the check is complete.
-/

import Ltl2tgba.Impl.Generic
import Ltl2tgba.Impl.Empty
import Ltl2tgba.Impl.Wdba
import Ltl2tgba.Impl.Post
import Ltl2tgba.Impl.Acc

namespace Ltl2tgba
namespace Parity

/-! ## Renaming colours -/

/-- The marks of every edge (transition-based) or every state
(state-based) of `A` replaced by `h` of them, with `k` sets. -/
def recolor (A : GAut) (h : List Nat → List Nat) (k : Nat) : GAut :=
  if A.stateBased then { A with stateMarks := A.stateMarks.map h, numSets := k }
  else { A with edges := A.edges.map (·.map fun e => { e with marks := h e.marks }), numSets := k }

/-- Colour `i` becomes `k - 1 - i`. -/
def revMarks (k : Nat) (M : List Nat) : List Nat := M.map (k - 1 - ·)

/-- Colour `i` becomes `i + 1`. -/
def shiftMarks (M : List Nat) : List Nat := M.map (· + 1)

/-- Colour `i` becomes `i + 1`, and no colour becomes colour `0`. -/
def shiftMaxMarks (M : List Nat) : List Nat := if M.isEmpty then [0] else M.map (· + 1)

/-- The least element of a list. -/
def least : List Nat → Option Nat
  | [] => none
  | m :: ms => some ((least ms).elim m (min m))

/-- The least colour only, and colour `k` for no colour. -/
def colorMarks (k : Nat) (M : List Nat) : List Nat :=
  match least M with
  | some m => [m]
  | none => [k]

/-- The parity kinds, `min` first. -/
def kinds : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

/-- The value of a condition when the sets `S` are visited infinitely
often. -/
def evalB (S : List Bool) : AccCond → Bool
  | .t => true
  | .f => false
  | .inf i => S.getD i false
  | .fin i => !S.getD i false
  | .and a b => evalB S a && evalB S b
  | .or a b => evalB S a || evalB S b

/-- Every list of `k` truth values. -/
def assignments : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (assignments k).flatMap fun l => [false :: l, true :: l]

/-- The most sets for which `sameOn` compares conditions. -/
def sameMax : Nat := 12

/-- Two conditions agree whenever only sets below `k` are visited
infinitely often (by truth table, for `k ≤ sameMax`). -/
def sameOn (k : Nat) (a b : AccCond) : Bool :=
  decide (k ≤ sameMax) && (assignments k).all fun S => evalB S a == evalB S b

/-- The first kind (`max`, `odd`) of parity condition among those allowed
by `wm` and `wo` that `E`'s condition is equivalent to, over its sets. -/
def fits (wm wo : Option Bool) (E : EAut) : Option (Bool × Bool) :=
  kinds.find? fun (mx, od) =>
    wm.all (· == mx) && wo.all (· == od) &&
      (E.acc == AccCond.parity mx od E.aut.numSets ||
        sameOn E.aut.numSets E.acc (AccCond.parity mx od E.aut.numSets))

/-- The first kind of parity condition that `E`'s condition is. -/
def kindOf (E : EAut) : Option (Bool × Bool) := fits none none E

/-- The style after `reverse` on `k` colours. -/
def revOdd (k : Nat) (od : Bool) : Bool := if k % 2 == 0 then !od else od

/-- `min` becomes `max` and back (colour `i` becomes `k - 1 - i`). -/
def reverse (E : EAut) : EAut :=
  let k := E.aut.numSets
  match kindOf E with
  | some (mx, od) => ⟨recolor E.aut (revMarks k) k, AccCond.parity (!mx) (revOdd k od) k⟩
  | none => E

/-- The other style (colour `i` becomes `i + 1`), for the kind `wm`. -/
def shift (wm : Option Bool) (E : EAut) : EAut :=
  let k := E.aut.numSets
  match fits wm none E with
  | some (false, od) => ⟨recolor E.aut shiftMarks (k + 1), AccCond.parity false (!od) (k + 1)⟩
  | some (true, od) => ⟨recolor E.aut shiftMaxMarks (k + 1), AccCond.parity true (!od) (k + 1)⟩
  | none => E

/-- With `min`: one colour per edge (or state). -/
def colorMin (E : EAut) : EAut :=
  let k := E.aut.numSets
  match kindOf E with
  | some (false, od) => ⟨recolor E.aut (colorMarks k) (k + 1), AccCond.parity false od (k + 1)⟩
  | _ => E

/-- One colour per edge (or state), for either kind. -/
def colorize (E : EAut) : EAut :=
  match kindOf E with
  | some (false, _) => colorMin E
  | some (true, _) => reverse (colorMin (reverse E))
  | none => E

/-- The condition written as the parity condition it is equivalent to,
of the kind (`wm`) and style (`wo`) asked for. -/
def canon (wm wo : Option Bool) (E : EAut) : EAut :=
  match fits wm wo E with
  | some (mx, od) => ⟨E.aut, AccCond.parity mx od E.aut.numSets⟩
  | none => E

/-- The kind `wm` asked for (by `reverse`). -/
def fixKind (wm : Option Bool) (E : EAut) : EAut :=
  if (fits wm none E).isSome then E else reverse E

/-- The style `wo` asked for (by `shift`). -/
def fixStyle (wm wo : Option Bool) (E : EAut) : EAut :=
  if (fits wm wo E).isSome then E else shift wm E

/-- The kind (`wm`) and style (`wo`) asked for, when `E` has a parity
condition, written as `AccCond.parity` prints it. -/
def toKind (wm wo : Option Bool) (E : EAut) : EAut :=
  if (fits wm wo E).isSome then canon wm wo E else canon wm wo (fixStyle wm wo (fixKind wm E))

/-- The ranks `r` never increase along an edge, and decrease along every
edge whose mark list does not satisfy `p`: such edges are on no cycle,
so every run eventually takes only edges that satisfy `p`. -/
def rankOk (A : GAut) (r : Array Nat) (p : List Nat → Bool) : Bool :=
  (List.range A.numStates).all fun q => (A.out q).all fun e =>
    decide (r.getD e.dst 0 ≤ r.getD q 0) &&
      (p (e.marks ++ A.marksOf q) || decide (r.getD e.dst 0 < r.getD q 0))

/-- `Inf(0)` when set 0 marks every edge (or state) on a cycle, and
`Fin(0)` when it marks none, as `t` without sets; the ranks are the
numbers of the strongly connected components (`Acc.components`, which
never increase along an edge). -/
def dropAll (E : EAut) : EAut :=
  let r := Acc.components E.aut
  if E.aut.numSets == 1 && ((E.acc == .inf 0 && rankOk E.aut r (·.contains 0)) ||
      (E.acc == .fin 0 && rankOk E.aut r (!·.contains 0))) then
    ⟨recolor E.aut (fun _ => []) 0, .t⟩
  else E

/-- A mark list with exactly one set (possibly repeated). -/
def single (M : List Nat) : Bool :=
  match M with
  | [] => false
  | c :: ms => ms.all (· == c)

/-! ## The validation of deterministic parity automata -/

/-- The accepting levels of `parity min od k`: the colours with the
accepting parity, and `k` (no colour) when it has it. -/
def levels (od : Bool) (k : Nat) : List Nat :=
  (List.range (k + 1)).filter fun c => (c % 2 == 1) == od

/-- The number of copies of `chain`. -/
def width (lv : List Nat) : Nat := lv.length + 1

/-- State `q` of copy `j` of `chain`. -/
def enc (lv : List Nat) (q j : Nat) : Nat := j + q * width lv

/-- The marks the run sees on edge `e` from `q`. -/
def stepMarks (A : GAut) (q : Nat) (e : IEdge) : List Nat := e.marks ++ A.marksOf q

/-- Edge `e` from `q` may be taken in the copy of level `c`. -/
def admits (A : GAut) (c q : Nat) (e : IEdge) : Bool := (stepMarks A q e).all (c ≤ ·)

/-- Edge `e` from `q` is marked in the copy of level `c` (of `k`). -/
def hits (A : GAut) (k c q : Nat) (e : IEdge) : Bool := k ≤ c || (stepMarks A q e).contains c

/-- The edges of state `s` of `chain`. -/
def chainOut (A : GAut) (k : Nat) (lv : List Nat) (s : Nat) : List IEdge :=
  let q := s / width lv
  let j := s % width lv
  if j = 0 then
    (A.out q).flatMap fun e => ⟨enc lv e.dst 0, e.label, []⟩ ::
      (List.range lv.length).map fun t => ⟨enc lv e.dst (t + 1), e.label, []⟩
  else
    let c := lv.getD (j - 1) 0
    ((A.out q).filter (admits A c q)).map fun e =>
      ⟨enc lv e.dst j, e.label, if hits A k c q e then [0] else []⟩

/-- A Büchi automaton that accepts every word that `A` with condition
`parity min od k` accepts. -/
def chain (A : GAut) (od : Bool) (k : Nat) : GAut :=
  let lv := levels od k
  ⟨enc lv A.start 0, Array.ofFn (n := A.numStates * width lv) (fun s => chainOut A k lv s.val),
    #[], 1, false⟩

/-- The largest product the validation explores. -/
def emptyLimit : Nat := 200000

/-- Every state has an edge for every letter (a check). -/
def isComplete (A : GAut) : Bool := A.edges.all fun es => missing es = .ff

/-- `P` is a deterministic complete automaton with condition
`parity min od` over its sets whose language is that of `A1` (the
automaton of `φ`) and disjoint from that of `An` (the automaton of
`¬φ`). -/
def valid (A1 An : GAut) (P : EAut) : Bool :=
  match fits (some false) none P with
  | some (_, od) =>
      P.aut.wfb && Wdba.isDet P.aut && isComplete P.aut &&
        Empty.isEmpty (chain P.aut od P.aut.numSets) An emptyLimit &&
        Empty.isEmpty A1 (chain P.aut (!od) P.aut.numSets) emptyLimit
  | none => false

end Parity
end Ltl2tgba
