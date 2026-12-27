/-
Module: SMV types and values

Specification: no C++ is modelled here.

The types are those that `smv_typecheckt` produces after `check_type`:
`bool`, `range` (`integer_range_typet`), `smv_enumeration`, `signedbv` and
`unsignedbv`, `array` (with an offset), `smv_set`, and `natural` (the type
of a shift distance after type checking).  `inst` is the type the C++ gives
to a `VAR` of module type; it has no values.

An enumeration type is a list of names.  The C++ sorts the elements
(`smv_enumeration_typet::normalize`) and compares types as ireps, so two
enumeration types are equal exactly when the sorted lists are equal; the
type checker keeps the lists sorted.
-/

namespace Smv

inductive Ty where
  | bool
  | range (lo hi : Int)
  | enum (elements : List String)
  | word (signed : Bool) (width : Nat)
  /-- `array lo..hi of t` -/
  | array (lo hi : Int) (element : Ty)
  | set (element : Ty)
  | natural
  | inst (module : String)
deriving Repr, BEq, DecidableEq, Inhabited

/-- Values.  A word value is its bit pattern, `0 ≤ v < 2 ^ width`, for
signed and unsigned words alike.  An array value lists its elements from
index `lo` upwards. -/
inductive Value where
  | bool (b : Bool)
  | int (i : Int)
  | enum (s : String)
  | word (signed : Bool) (width : Nat) (bits : Nat)
  | array (lo : Int) (elements : List Value)
deriving Repr, BEq, Inhabited

namespace Value

/-- The word with the given width whose bit pattern is `i` modulo
`2 ^ width`. -/
def ofInt (signed : Bool) (width : Nat) (i : Int) : Value :=
  .word signed width (i % (2 ^ width : Nat)).toNat

/-- The integer a word denotes: two's complement for signed words. -/
def wordToInt (signed : Bool) (width bits : Nat) : Int :=
  if signed && width > 0 && bits ≥ 2 ^ (width - 1) then
    (bits : Int) - (2 ^ width : Nat)
  else bits

end Value

namespace Ty

/-- `integer_bitvector_typet::smallest()` and `largest()` -/
def wordMin (signed : Bool) (width : Nat) : Int :=
  if signed && width > 0 then -((2 ^ (width - 1) : Nat) : Int) else 0

def wordMax (signed : Bool) (width : Nat) : Int :=
  if signed && width > 0 then ((2 ^ (width - 1) : Nat) : Int) - 1
  else ((2 ^ width : Nat) : Int) - 1

/-- Does the value belong to the type?  This is the state space: a variable
of type `0..3` only ever holds `0`, `1`, `2` or `3`. -/
def has : Ty → Value → Bool
  | .bool, .bool _ => true
  | .range lo hi, .int i => lo ≤ i && i ≤ hi
  | .enum es, .enum s => es.contains s
  | .word s w, .word s' w' b => s == s' && w == w' && b < 2 ^ w
  | .array lo hi t, .array lo' vs =>
    lo == lo' && vs.length == (hi - lo + 1).toNat && vs.all (has t ·)
  | .natural, .int i => 0 ≤ i
  | _, _ => false

/-- The list of all values of a type, if it is finite and small enough
to list; `none` otherwise.  `limit` bounds the length. -/
def domain (limit : Nat) : Ty → Option (List Value)
  | .bool => some [.bool false, .bool true]
  | .range lo hi =>
    let n := (hi - lo + 1).toNat
    if n ≤ limit then some ((List.range n).map fun (k : Nat) => Value.int (lo + (k : Int))) else none
  | .enum es => some (es.map .enum)
  | .word s w =>
    if 2 ^ w ≤ limit then some ((List.range (2 ^ w)).map (.word s w ·)) else none
  | .array lo hi t => do
    let d ← domain limit t
    let n := (hi - lo + 1).toNat
    let rec prod : Nat → List (List Value)
      | 0 => [[]]
      | k + 1 => (prod k).flatMap fun vs => d.map (· :: vs)
    if d.length ^ n ≤ limit then
      some ((prod n).map (.array lo ·))
    else none
  | _ => none

/-- How a type is written in SMV -/
def toString : Ty → String
  | .bool => "boolean"
  | .range lo hi => s!"{lo}..{hi}"
  | .enum es => "{ " ++ ", ".intercalate es ++ " }"
  | .word true w => s!"signed word[{w}]"
  | .word false w => s!"unsigned word[{w}]"
  | .array lo hi t => s!"array {lo}..{hi} of {t.toString}"
  | .set t => s!"set of {t.toString}"
  | .natural => "natural"
  | .inst m => m

instance : ToString Ty := ⟨Ty.toString⟩

def isWord : Ty → Bool
  | .word _ _ => true
  | _ => false

def isSet : Ty → Bool
  | .set _ => true
  | _ => false

end Ty

namespace Value

def toString : Value → String
  | .bool true => "TRUE"
  | .bool false => "FALSE"
  | .int i => s!"{i}"
  | .enum s => s
  | .word true w b =>
    -- as ebmc prints it: the sign, then the magnitude
    let v := wordToInt true w b
    if v < 0 then s!"-0sd{w}_{v.natAbs}" else s!"0sd{w}_{v.natAbs}"
  | .word false w b => s!"0ud{w}_{b}"
  | .array _ vs => "[" ++ ", ".intercalate (vs.map toString) ++ "]"

instance : ToString Value := ⟨Value.toString⟩

end Value

end Smv
