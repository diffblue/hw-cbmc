/-
Module: The rewrite, as implemented

Author: generated for diffblue/hw-cbmc, src/temporal-logic/rewrite_abort.cpp

A transcription of `abort_rec` and `abort_ranged`.  One clause per `else if`
arm, in the order the C++ tests them.

    static exprt guard(const exprt &condition, exprt what)
    {
      return or_exprt{condition, std::move(what)};
    }

`abort_rec` dispatches on the node and falls through to
`throw rewrite_abort_unsupportedt{property}`; here the fragment is the
`Formula` type, so there is nothing to throw.  The arms the C++ has and this
model folds into others are noted in `Syntax.lean`:
`ID_sva_s_eventually` with `ID_F`, `ID_sva_always` with `ID_G`,
`ID_sva_s_until` with `ID_U`, `ID_sva_until` with `ID_weak_U`, and
`ID_sva_until_with` / `ID_sva_s_until_with` with `ID_R` / `ID_strong_R` after
the operand swap.
-/

import RewriteAbort.Semantics

namespace RewriteAbort

variable {S : Type}

/-- `guard b what` : `b ∨ what`.  The C++ `guard`. -/
def guard (b : S → Prop) (what : Formula S) : Formula S :=
  .or (.atom b) what

/-- `ranged b lo extra op conj` : the C++

    static exprt abort_ranged(
      const mp_integer &from, const std::optional<mp_integer> &to,
      const exprt &op, const exprt &condition, bool conjunctive)

for a window starting at `lo` of length `extra`, where `op` is the already
rewritten operand -- the C++ likewise computes `abort_rec(ranged.op(), ...)`
once and passes it down.  `conj` is `conjunctive`: `true` unfolds
`always [lo:hi]`, `false` unfolds `s_eventually [lo:hi]`. -/
def ranged (b : S → Prop) (lo : Nat) (extra : Option Nat) (op : Formula S)
    (conj : Bool) : Formula S :=
  match lo with
  | lo + 1 =>
      -- always [m:n] φ is X always [m-1:n-1] φ, and likewise for s_eventually
      guard b (.X (ranged b lo extra op conj))
  | 0 =>
      match extra with
      | none =>
          -- always [0:$] φ is G φ, and s_eventually [0:$] φ is F φ
          if conj then .W op (.atom b) else .F op
      | some 0 => op
      | some (e + 1) =>
          let rest := guard b (.X (ranged b 0 (some e) op conj))
          if conj then .and op rest else .or op rest
termination_by lo + (match extra with | none => 0 | some e => e)

/-- `A b φ` : the C++ `abort_rec(φ, b)`, the rewrite of the operand of
`accept_on (b) φ`.

The only arm that introduces `b` explicitly is `X`, besides the atom.  For
every other operator "`b` holds now" already implies that the rewritten
operand holds now, which is `guard_sat` in `Correctness.lean`. -/
def A (b : S → Prop) : Formula S → Formula S
  | .atom p => guard b (.atom p)
  | .and φ ψ => .and (A b φ) (A b ψ)
  | .or φ ψ => .or (A b φ) (A b ψ)
  | .X φ => guard b (.X (A b φ))
  | .F φ => .F (A b φ)
  | .G φ => .W (A b φ) (.atom b)
  | .U φ ψ => .U (A b φ) (A b ψ)
  | .R φ ψ => .R (A b φ) (A b ψ)
  | .W φ ψ => .W (A b φ) (A b ψ)
  | .M φ ψ => .M (A b φ) (A b ψ)
  | .rangedG lo e φ => ranged b lo e (A b φ) true
  | .rangedF lo e φ => ranged b lo e (A b φ) false

end RewriteAbort
