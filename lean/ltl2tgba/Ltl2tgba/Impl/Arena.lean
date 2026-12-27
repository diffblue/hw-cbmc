/-
Module: Implementation — shared edge labels

The `Bdd` trees of `Impl/Bdd.lean` share no nodes, so the labels that the
successor computation builds can grow exponentially with the number of
propositions, although the same Boolean functions have small decision
diagrams.  An `Arena` stores labels as identifiers of hash-consed nodes:
identifier 0 is false, 1 is true, and `k + 2` is the node whose
proposition, low child and high child are at position `k` of `vars`,
`los` and `his`.  `uniq` (for nodes with small fields, by a packed key)
and `uniqBig` (for the others) find the identifier of a node, so equal
nodes get one identifier.  `cks` and `cvs` are a direct-mapped cache of
operation results: an entry holds the code of an operation and its
arguments, plus one, and the result.  An entry is overwritten when
another code maps to it, and the cache grows with the number of nodes.

The operations repeat the case distinctions of the `Bdd` operations on
identifiers.  `Proof/Arena.lean` proves that, for an arena whose tables
are consistent, `toBdd` of a result is exactly the `Bdd` operation applied
to `toBdd` of the arguments, so the arena only changes how fast labels are
computed, not which labels are computed.
-/

import Std.Data.HashMap
import Ltl2tgba.Impl.Bdd

namespace Ltl2tgba

/-- Hash-consed decision diagram nodes with operation caches. -/
structure Arena where
  vars : Array Nat
  los : Array Nat
  his : Array Nat
  uniq : Std.HashMap Nat Nat
  uniqBig : Std.HashMap (Nat × Nat × Nat) Nat
  cks : Array Nat
  cvs : Array Nat

namespace Arena

/-- The initial number of entries of the operation cache. -/
def cacheSize : Nat := 256

/-- The largest number of entries of the operation cache. -/
def cacheMax : Nat := 2 ^ 20

/-- The cache code of operation `op` on a pair of identifiers below `2 ^ 30`. -/
def code (op x y : Nat) : Nat := (x * 2 ^ 30 + y) * 4 + op

/-- Whether a pair has a cache code. -/
def small (x y : Nat) : Bool := x < 2 ^ 30 && y < 2 ^ 30

/-- The cache entry of a code. -/
def slot (n c : Nat) : Nat := ((UInt64.ofNat c * 0x9E3779B97F4A7C15) >>> 32).toNat % n

/-- The arena with no node. -/
def empty : Arena :=
  ⟨Array.emptyWithCapacity 256, Array.emptyWithCapacity 256, Array.emptyWithCapacity 256,
    Std.HashMap.emptyWithCapacity 256, ∅, Array.replicate cacheSize 0, Array.replicate cacheSize 0⟩

/-- The proposition of node `i` (meaningful for `2 ≤ i`). -/
def var (a : Arena) (i : Nat) : Nat := a.vars.getD (i - 2) 0

/-- The low child of node `i`. -/
def lo (a : Arena) (i : Nat) : Nat := a.los.getD (i - 2) 0

/-- The high child of node `i`. -/
def hi (a : Arena) (i : Nat) : Nat := a.his.getD (i - 2) 0

/-- The number of identifiers. -/
def size (a : Arena) : Nat := a.vars.size + 2

/-- Add a node. -/
def push (a : Arena) (v l h : Nat) : Arena :=
  let a := { a with vars := a.vars.push v, los := a.los.push l, his := a.his.push h }
  if a.cks.size ≤ a.vars.size && a.cks.size < cacheMax then
    { a with cks := Array.replicate (2 * a.cks.size) 0, cvs := Array.replicate (2 * a.cks.size) 0 }
  else a

/-- The cached result of operation `op` on `x` and `y`, if the cache
entry of the pair holds it. -/
def cached (a : Arena) (op x y : Nat) : Option Nat :=
  if small x y then
    let c := code op x y
    let i := slot a.cks.size c
    if a.cks.getD i 0 = c + 1 then some (a.cvs.getD i 0) else none
  else none

/-- Remember that `z` is the result of operation `op` on `x` and `y`. -/
def remember (a : Arena) (op x y z : Nat) : Arena :=
  if small x y then
    let c := code op x y
    let i := slot a.cks.size c
    { a with cks := a.cks.set! i (c + 1), cvs := a.cvs.set! i z }
  else a

/-- The tree of an identifier.  Children are older than their parent, so
a child identifier that is not smaller only occurs in inconsistent
arenas. -/
def toBdd (a : Arena) (i : Nat) : Bdd :=
  if i = 0 then .ff
  else if i = 1 then .tt
  else
    let l := a.lo i
    let h := a.hi i
    if _ : l < i ∧ h < i then .node (a.var i) (a.toBdd l) (a.toBdd h) else .ff
termination_by i

/-- Whether a node has a packed key. -/
def packable (v l h : Nat) : Bool := v < 2 ^ 20 && l < 2 ^ 21 && h < 2 ^ 21

/-- The packed key of a node. -/
def pack (v l h : Nat) : Nat := (v * 2 ^ 21 + l) * 2 ^ 21 + h

/-- The identifier of a node, made when it is new.  Nodes with small
fields are found by a packed key, the others by the triple. -/
def node (a : Arena) (v l h : Nat) : Nat × Arena :=
  if packable v l h then
    match a.uniq[pack v l h]? with
    | some i => (i, a)
    | none =>
        let i := a.size
        let a := a.push v l h
        (i, { a with uniq := a.uniq.insert (pack v l h) i })
  else
    match a.uniqBig[(v, l, h)]? with
    | some i => (i, a)
    | none =>
        let i := a.size
        let a := a.push v l h
        (i, { a with uniqBig := a.uniqBig.insert (v, l, h) i })

/-- A node, unless both children are the same (as `Bdd.mk`). -/
def mkNode (a : Arena) (v l h : Nat) : Nat × Arena :=
  if l = h then (l, a) else a.node v l h

/-- The identifier of a tree. -/
def ofBdd (a : Arena) : Bdd → Nat × Arena
  | .ff => (0, a)
  | .tt => (1, a)
  | .node v lo hi =>
      let (l, a) := a.ofBdd lo
      let (h, a) := a.ofBdd hi
      a.node v l h

/-- Negation (as `Bdd.not`). -/
def not (a : Arena) (x : Nat) : Nat × Arena :=
  if x = 0 then (1, a)
  else if x = 1 then (0, a)
  else
    match a.cached 3 x 0 with
    | some z => (z, a)
    | none =>
        let v := a.var x
        let l := a.lo x
        let h := a.hi x
        if _ : l < x ∧ h < x then
          let (r1, a) := a.not l
          let (r2, a) := a.not h
          let (z, a) := a.node v r1 r2
          (z, a.remember 3 x 0 z)
        else (0, a)
termination_by x

/-- Conjunction (as `Bdd.and`). -/
def and (a : Arena) (x y : Nat) : Nat × Arena :=
  if x = 0 then (0, a)
  else if y = 0 then (0, a)
  else if x = 1 then (y, a)
  else if y = 1 then (x, a)
  else
    match a.cached 0 x y with
    | some z => (z, a)
    | none =>
        let v := a.var x
        let l := a.lo x
        let h := a.hi x
        let v' := a.var y
        let l' := a.lo y
        let h' := a.hi y
        if _ : l < x ∧ h < x ∧ l' < y ∧ h' < y then
          let (z, a) :=
            if v = v' then
              let (r1, a) := a.and l l'
              let (r2, a) := a.and h h'
              a.mkNode v r1 r2
            else if v < v' then
              let (r1, a) := a.and l y
              let (r2, a) := a.and h y
              a.mkNode v r1 r2
            else
              let (r1, a) := a.and x l'
              let (r2, a) := a.and x h'
              a.mkNode v' r1 r2
          (z, a.remember 0 x y z)
        else (0, a)
termination_by x + y

/-- Disjunction (as `Bdd.or`). -/
def or (a : Arena) (x y : Nat) : Nat × Arena :=
  if x = 1 then (1, a)
  else if y = 1 then (1, a)
  else if x = 0 then (y, a)
  else if y = 0 then (x, a)
  else
    match a.cached 1 x y with
    | some z => (z, a)
    | none =>
        let v := a.var x
        let l := a.lo x
        let h := a.hi x
        let v' := a.var y
        let l' := a.lo y
        let h' := a.hi y
        if _ : l < x ∧ h < x ∧ l' < y ∧ h' < y then
          let (z, a) :=
            if v = v' then
              let (r1, a) := a.or l l'
              let (r2, a) := a.or h h'
              a.mkNode v r1 r2
            else if v < v' then
              let (r1, a) := a.or l y
              let (r2, a) := a.or h y
              a.mkNode v r1 r2
            else
              let (r1, a) := a.or x l'
              let (r2, a) := a.or x h'
              a.mkNode v' r1 r2
          (z, a.remember 1 x y z)
        else (0, a)
termination_by x + y

/-- `x` and not `y` (as `Bdd.andNot`). -/
def andNot (a : Arena) (x y : Nat) : Nat × Arena :=
  if x = 0 then (0, a)
  else if y = 1 then (0, a)
  else if y = 0 then (x, a)
  else if x = 1 then a.not y
  else
    match a.cached 2 x y with
    | some z => (z, a)
    | none =>
        let v := a.var x
        let l := a.lo x
        let h := a.hi x
        let v' := a.var y
        let l' := a.lo y
        let h' := a.hi y
        if _ : l < x ∧ h < x ∧ l' < y ∧ h' < y then
          let (z, a) :=
            if v = v' then
              let (r1, a) := a.andNot l l'
              let (r2, a) := a.andNot h h'
              a.mkNode v r1 r2
            else if v < v' then
              let (r1, a) := a.andNot l y
              let (r2, a) := a.andNot h y
              a.mkNode v r1 r2
            else
              let (r1, a) := a.andNot x l'
              let (r2, a) := a.andNot x h'
              a.mkNode v' r1 r2
          (z, a.remember 2 x y z)
        else (0, a)
termination_by x + y

end Arena

end Ltl2tgba
