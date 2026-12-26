/-
Module: Model of the interpolant computation

Models `cadical_itpt::interpolant` and the proof that `itp_tracert` records
(src/interpolation/cadical_itp.cpp).

The labels.  `cadical_itpt::lcnf` marks each variable of a clause with the
partition that is current when the clause is added:

```cpp
const unsigned char mask = partition == partitiont::A ? in_A : in_B;
for(const auto &lit : bv)
  if(!lit.is_false())
  {
    occurrence[lit.var_no()] |= mask;
    solver->add(lit.dimacs());
  }
```

and `interpolant` classifies a variable by these marks:

```cpp
auto is_A_local = [this](std::size_t var)
{ return var < occurrence.size() && occurrence[var] == in_A; };
bool cadical_itpt::is_shared(literalt::var_not var) const
{ return var < occurrence.size() && occurrence[var] == (in_A | in_B); }
```

The partial interpolant of an original clause:

```cpp
if(clause.kind == kindt::B)
  return itp_aigt::const_true;
auto result = itp_aigt::const_false;
for(auto lit : clause.literals)
{
  auto var = var_of(lit);
  if(is_shared(narrow_cast<literalt::var_not>(var)))
  {
    auto leaf = dest.leaf(narrow_cast<unsigned>(var));
    result = dest.lor(result, lit < 0 ? itp_aigt::neg(leaf) : leaf);
  }
}
return result;
```

The partial interpolant of a derived clause, from its chain of antecedents
(`derived_interpolant`): first, forward, the unit literal of each
antecedent under the negation of the clause and the earlier units, up to the
conflict; then, backward from the conflict, a resolution step on the unit
literal of each antecedent whose complement is in the resolvent:

```cpp
for(auto lit : clause.literals)
  assign(-lit);
for(std::size_t i = 0; i < chain.size(); i++)
{
  const auto &antecedent = clauses.at(chain[i]);
  int unit = 0;
  for(auto lit : antecedent.literals)
  {
    if(lit_value(lit) < 0)
      continue;
    INVARIANT(unit == 0 || unit == lit, "chain must be unit propagation");
    unit = lit;
  }
  if(unit == 0) { conflict = i; break; }
  units.push_back(unit);
  assign(unit);
}
INVARIANT(conflict < chain.size(), "chain must end in a conflict");

for(auto lit : clauses.at(chain[conflict]).literals)
  add_to_resolvent(lit);
auto result = itp.at(chain[conflict]);
for(std::size_t i = conflict; i-- > 0;)
{
  int unit = units[i];
  if(!in_resolvent(-unit))
    continue; // antecedent not needed
  resolvent[var_of(unit)] = 0;
  for(auto lit : clauses.at(chain[i]).literals)
    if(lit != unit)
      add_to_resolvent(lit);
  auto antecedent_itp = itp.at(chain[i]);
  if(is_A_local(var_of(unit)))
    result = dest.lor(result, antecedent_itp);
  else
    result = dest.land(result, antecedent_itp);
}
```

The assignment and the resolvent are arrays indexed by variable in the C++
and lists of literals here.  They agree while the assignment assigns no
variable both ways and the resolvent contains no variable with both signs;
the units are unassigned or true when they are assigned, so this can fail
only for a tautological clause, which has no chain (see below).

The proof.  `itp_tracert` stores every clause that CaDiCaL reports, by id,
with the partition that is current when an original clause is added (CaDiCaL
reports it synchronously, from `solver->add(0)`):

```cpp
auto kind = owner.get_partition() == cadical_itpt::partitiont::A
              ? kindt::A : kindt::B;
clauses[id] = clauset{kind, literals, {}};
...
clauses[id] = clauset{kindt::DERIVED, literals, chain};
```

`interpolant` computes the partial interpolants of the cone of the empty
clause by a memoizing depth-first traversal.  Each one is a function of the
clause and of the partial interpolants of its antecedents, so the
traversal computes the same values as `run` below, which goes through the
proof in the order in which CaDiCaL reports it (antecedents first) and
skips a clause whose partial interpolant cannot be computed; the C++ fails
an INVARIANT if such a clause is in the cone of the empty clause.

```cpp
INVARIANT(
  clauses.at(tracer->empty_clause_id).literals.empty(),
  "the refutation must end in the empty clause");
...
INVARIANT(!clause.chain.empty(), "antecedent must have a chain");
itp[id] = derived_interpolant(clause);
...
return itp.at(tracer->empty_clause_id);
```

Not modelled: clauses that CaDiCaL restores after weakening them
(`weaken_minus`, `add_original_clause` with `restored`), which keep the
record that they had; CaDiCaL restores clauses only for incremental use, and
`cadical_itpt` solves once.  Clause ids are assumed to be unique.
-/

import Interpolation.Spec.Cnf
import Interpolation.Impl.Aig

namespace Interpolation

/-- The partition of an original clause. -/
inductive Kind where
  | A
  | B
  deriving DecidableEq, Repr

/-- The marks in `occurrence`: whether a variable occurs in an A clause, and
whether it occurs in a B clause. -/
structure Labels where
  inA : Nat → Bool
  inB : Nat → Bool

namespace Labels

/-- `is_shared`. -/
def shared (L : Labels) (v : Nat) : Bool := L.inA v && L.inB v

/-- `is_A_local`. -/
def aLocal (L : Labels) (v : Nat) : Bool := L.inA v && !L.inB v

end Labels

/-- The leaf of a literal: `lit < 0 ? itp_aigt::neg(leaf) : leaf`. -/
def litFormula (l : Lit) : Formula :=
  if l.pos then .leaf l.var else Formula.not (.leaf l.var)

/-- One iteration of the loop over the literals of an A clause. -/
def addShared (L : Labels) (acc : Formula) (l : Lit) : Formula :=
  if L.shared l.var then Formula.lor acc (litFormula l) else acc

/-- The partial interpolant of an original clause: `original_interpolant`. -/
def originalItp (L : Labels) : Kind → Clause → Formula
  | .B, _ => .const true
  | .A, c => c.foldl (addShared L) (.const false)

/-- The combination of two partial interpolants at a resolution step on
`pivot`. -/
def combine (L : Labels) (pivot : Nat) (p q : Formula) : Formula :=
  if L.aLocal pivot then Formula.lor p q else Formula.land p q

/-- What the forward loop finds for an antecedent. -/
inductive UnitResult where
  /-- `unit == 0`: all literals are falsified. -/
  | conflict
  /-- the single literal that is not falsified -/
  | unit (u : Lit)
  /-- two different literals are not falsified: the INVARIANT fails -/
  | notUnit

/-- The literals that the trail `τ` (the literals assigned true) does not
falsify, and the verdict of the forward loop on them. -/
def unitOf (τ : List Lit) (c : Clause) : UnitResult :=
  match c.filter (fun l => decide (l.neg ∉ τ)) with
  | [] => .conflict
  | u :: rest => if rest.all (· == u) then .unit u else .notUnit

/-- The forward loop.  For the antecedents up to the conflict, it returns
each with its unit literal, and the conflicting antecedent.  `none` when an
INVARIANT of the loop fails. -/
def forward (τ : List Lit) :
    List (Clause × Formula) → Option (List (Clause × Formula × Lit) × (Clause × Formula))
  | [] => none
  | (c, p) :: rest =>
    match unitOf τ c with
    | .conflict => some ([], (c, p))
    | .unit u => (forward (u :: τ) rest).map fun r => ((c, p, u) :: r.1, r.2)
    | .notUnit => none

/-- One iteration of the backward loop: the resolvent and the partial
interpolant after the antecedent `c` with unit literal `u`. -/
def resolveStep (L : Labels) (st : Clause × Formula) (a : Clause × Formula × Lit) :
    Clause × Formula :=
  if a.2.2.neg ∈ st.1 then
    (st.1.filter (· != a.2.2.neg) ++ a.1.filter (· != a.2.2),
     combine L a.2.2.var st.2 a.2.1)
  else st

/-- The backward loop, from the conflict to the first antecedent. -/
def backward (L : Labels) (us : List (Clause × Formula × Lit))
    (conf : Clause × Formula) : Clause × Formula :=
  us.reverse.foldl (resolveStep L) conf

/-- `derived_interpolant` for the clause `D` with the given antecedents
(clauses and their partial interpolants). -/
def replayItp (L : Labels) (D : Clause) (ants : List (Clause × Formula)) : Option Formula :=
  (forward (D.map Lit.neg) ants).map fun r => (backward L r.1 r.2).2

/-- A clause of the proof, as `itp_tracert` records it. -/
inductive Step where
  | original (k : Kind) (c : Clause)
  | derived (c : Clause) (chain : List Nat)

/-- The clauses whose partial interpolants are known, by id. -/
abbrev Env := List (Nat × Clause × Formula)

/-- The clause and partial interpolant with the given id. -/
def Env.find (env : Env) (id : Nat) : Option (Clause × Formula) :=
  (env.find? (fun e => e.1 == id)).map (·.2)

/-- The antecedents with the given ids: `clauses.at(chain[i])` and
`itp.at(chain[i])`. -/
def Env.findAll (env : Env) : List Nat → Option (List (Clause × Formula))
  | [] => some []
  | id :: ids =>
    match env.find id, env.findAll ids with
    | some a, some as => some (a :: as)
    | _, _ => none

/-- The partial interpolant of one clause of the proof.  A derived clause
without a chain (a tautology) gets none. -/
def stepItp (L : Labels) (env : Env) : Step → Option (Clause × Formula)
  | .original k c => some (c, originalItp L k c)
  | .derived c chain =>
    if chain = [] then none
    else
      match env.findAll chain with
      | none => none
      | some ants => (replayItp L c ants).map fun p => (c, p)

/-- The partial interpolants of all clauses of the proof, in the order in
which they are reported. -/
def run (L : Labels) : List (Nat × Step) → Env → Env
  | [], env => env
  | (id, s) :: rest, env =>
    match stepItp L env s with
    | some r => run L rest ((id, r) :: env)
    | none => run L rest env

/-- `cadical_itpt::interpolant`: the partial interpolant of the empty
clause with id `emptyId`. -/
def interpolant (L : Labels) (proof : List (Nat × Step)) (emptyId : Nat) :
    Option Formula :=
  match (run L proof []).find emptyId with
  | some ([], p) => some p
  | _ => none

end Interpolation
