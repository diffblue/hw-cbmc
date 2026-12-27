/-
Module: Implementation — labels as sets of letter classes

The unverified solvers (the simulation relations of `Impl/Sim.lean` and
`Impl/RevSim.lean`, the games of `Impl/ValRed.lean`) test many times
whether a label meets another one or is covered by a union of others.
A list of labels splits the letters into *classes*: nonempty sets of
letters on which every label of the list is true everywhere or nowhere.
Each label of the list is then the union of the classes it meets, and as
a bit mask over the classes (`Masks`) intersection, union and inclusion
are `&&&`, `|||` and a comparison on numbers.  When the labels read at
most `ttVars` propositions, the classes are the letters and a mask is
the truth table of the label, computed in one pass over the tree.
Otherwise classes are found by splitting `tt` by each label and given up
beyond `maxClasses`, so that the masks stay small numbers.

The tests read labels as reduced ordered trees, where `.ff` is the only
empty label, as the label operations of `Impl/Bdd.lean` produce them.
Nothing here is proved; the results of the solvers are checked.
-/

import Std.Data.HashMap
import Std.Data.HashSet
import Ltl2tgba.Impl.Bdd

namespace Ltl2tgba
namespace Classes

/-- Powers of two below `2 ^ 63`.  The runtime's `Nat.shiftLeft` and
`Nat.pow` go through big-number arithmetic even for small results, so
bit masks are built by multiplying with these. -/
def pow2Table : Array Nat := (Array.range 63).map (2 ^ ·)

/-- `2 ^ m`, from the table when it is small. -/
@[inline] def pow2 (m : Nat) : Nat := if m < 63 then pow2Table.getD m 0 else 2 ^ m

/-- `x <<< m`, by multiplication. -/
@[inline] def shl (x m : Nat) : Nat := x * pow2 m

/-- The most classes; masks then stay below `2 ^ 62`. -/
def maxClasses : Nat := 62

/-- Split each class by `l` into its parts inside and outside `l`. -/
def split (l : Bdd) (cs : Array Bdd) : Array Bdd :=
  cs.foldl (init := #[]) fun acc c =>
    match c.andNot l with
    | .ff => acc.push c
    | b =>
        match c.and l with
        | .ff => acc.push c
        | a => (acc.push a).push b

/-- The classes of the labels `ls` within `u`: nonempty, disjoint, with
union `u`, and each inside or outside every label of `ls`; `none` beyond
`maxClasses`. -/
def within (u : Bdd) (ls : List Bdd) : Option (Array Bdd) :=
  go ls (match u with | .ff => #[] | _ => #[u])
where
  go : List Bdd → Array Bdd → Option (Array Bdd)
    | [], cs => some cs
    | l :: ls, cs =>
        let cs' := split l cs
        if cs'.size ≤ maxClasses then go ls cs' else none

/-- The classes that meet `l`, as a bit mask; exact for a label that is
a union of classes. -/
def mask (cs : Array Bdd) (l : Bdd) : Nat :=
  (cs.foldl (init := (0, 1)) fun (m, b) c =>
    (if c.and l = .ff then m else m ||| b, 2 * b)).1

/-- The marks of a list as a bit mask. -/
def bits (ms : List Nat) : Nat := ms.foldl (fun b m => b ||| pow2 m) 0

/-- Truth tables are used for labels over at most this many propositions
(tables below `2 ^ 32`). -/
def ttVars : Nat := 5

/-- One more than the largest proposition a label reads. -/
def varBound : Bdd → Nat
  | .tt | .ff => 0
  | .node v lo hi => max (v + 1) (max (varBound lo) (varBound hi))

/-- The letters over `k` propositions that set proposition `v`, as a bit
mask (letter `i` sets `v` when bit `v` of `i` is set). -/
def varBits (k v : Nat) : Nat :=
  (List.range (pow2 k)).foldl (fun m i => if i.testBit v then m ||| pow2 i else m) 0

/-- The truth table of a label over the propositions of `vb` (`vb[v]` is
`varBits k v`, `full` the mask of all letters). -/
def table (vb : Array Nat) (full : Nat) : Bdd → Nat
  | .tt => full
  | .ff => 0
  | .node v lo hi =>
      let m := vb.getD v 0
      (table vb full lo &&& (full ^^^ m)) ||| (table vb full hi &&& m)

/-- The masks of a list of labels: truth tables, or masks over its
classes. -/
inductive Masks where
  | tables (vb : Array Nat) (full : Nat)
  | classes (cs : Array Bdd) (memo : Std.HashMap Bdd Nat)

/-- The masks of the labels `ls`; `none` beyond `maxClasses` classes. -/
def Masks.of (ls : List Bdd) : Option Masks :=
  let k := ls.foldl (fun k l => max k (varBound l)) 0
  if k ≤ ttVars then
    some (.tables ((Array.range k).map (varBits k)) (pow2 (pow2 k) - 1))
  else
    let ds := (ls.foldl (fun (acc : List Bdd × Std.HashSet Bdd) l =>
      if acc.2.contains l then acc else (l :: acc.1, acc.2.insert l)) ([], {})).1.reverse
    match within .tt ds with
    | some cs => some (.classes cs (ds.foldl (fun t l => t.insert l (mask cs l)) {}))
    | none => none

/-- The mask of a label of the list. -/
def Masks.get : Masks → Bdd → Nat
  | .tables vb full, l => table vb full l
  | .classes cs memo, l =>
      match memo[l]? with
      | some m => m
      | none => mask cs l

end Classes
end Ltl2tgba
