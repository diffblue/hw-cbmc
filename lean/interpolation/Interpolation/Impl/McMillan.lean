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

The partial interpolant of an original clause: `const_true` for a B
clause, and for an A clause

```cpp
auto shared_literals = [&](const std::vector<int> &literals)
{
auto result = itp_aigt::const_false;
for(auto lit : literals)
{
  auto var = var_of(lit);
  if(is_shared(narrow_cast<literalt::var_not>(var)))
  {
    auto leaf = dest.leaf(narrow_cast<unsigned>(var));
    result = dest.lor(result, lit < 0 ? itp_aigt::neg(leaf) : leaf);
  }
}
return result;
};
```

The partial interpolant of a mixed lemma, from its chain of antecedents
(`derived_interpolant`): first, forward, the unit literal of each
antecedent under the negation of the clause and the earlier units, up to the
conflict; then, backward from the conflict, a resolution step on the unit
literal of each antecedent whose complement is in the resolvent:

```cpp
for(auto lit : D)
  assign(-lit, 0);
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
  assign(unit, chain[i]);
}
INVARIANT(conflict < chain.size(), "chain must end in a conflict");

for(auto lit : clauses.at(chain[conflict]).literals)
  add_to_resolvent(lit);
auto result = itp.at(chain[conflict]).second;
for(std::size_t i = conflict; i-- > 0;)
{
  int unit = units[i];
  if(!in_resolvent(-unit))
    continue; // antecedent not needed
  resolvent[var_of(unit)] = 0;
  for(auto lit : clauses.at(chain[i]).literals)
    if(lit != unit)
      add_to_resolvent(lit);
  auto antecedent_itp = itp.at(chain[i]).second;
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

`interpolant` first trims the proof: backward from the empty clause, it
derives each lemma of the core again by unit propagation (`derive`) over
the antecedents of its chain, and only the antecedents that this derivation
needs join the core.  It then computes the color and the partial interpolant
of each clause of the core by a memoizing depth-first traversal; for a
lemma, from a derivation over the antecedents that the trimming kept:

```cpp
if(auto chain_A = colored_chain(D, candidates, colort::A))
{
  forward(D, *chain_A); // the check of the chain
  itp[id] = {colort::A, shared_literals(D)};
}
else if(auto chain_B = colored_chain(D, candidates, colort::B))
{
  forward(D, *chain_B); // the check of the chain
  itp[id] = {colort::B, itp_aigt::const_true};
}
else
{
  // propagate with the A-colored clauses first
  auto chain = derive(D, candidates, ...).value_or(candidates);
  itp[id] = {colort::MIXED, derived_interpolant(D, chain)};
}
```

where `colored_chain` requires the variables of `D` to occur in the
partition of the color, and a derivation over the antecedents of that color
only.  Each entry is a function of the clause and of the entries of the
antecedents of the chosen chain, so the traversal computes the same entries
as `run` below, which goes through the proof in the order in which CaDiCaL
reports it (antecedents first), with the chosen chains given by `Pick`, and
skips a clause whose entry cannot be computed; the C++ fails an INVARIANT if
such a clause is in the core.

```cpp
INVARIANT(
  clauses.at(empty_id).literals.empty(),
  "the refutation must end in the empty clause");
...
INVARIANT(!clause.chain.empty(), "antecedent must have a chain");
...
return itp.at(empty_id).second;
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

/-- The color of a clause: `colort`.  An A-colored clause is implied by the
A clauses, a B-colored one by the B clauses. -/
inductive Color where
  | A
  | B
  | mixed
  deriving DecidableEq, Repr

/-- The color of an original clause. -/
def Kind.color : Kind → Color
  | .A => .A
  | .B => .B

/-- What `interpolant` knows about a clause of the core: its literals, its
partial interpolant and its color. -/
structure Entry where
  clause : Clause
  itp : Formula
  color : Color

/-- The clauses whose partial interpolants are known, by id. -/
abbrev Env := List (Nat × Entry)

/-- The entry with the given id: `clauses.at(id)` and `itp.at(id)`. -/
def Env.find (env : Env) (id : Nat) : Option Entry :=
  (env.find? (fun e => e.1 == id)).map (·.2)

/-- The antecedents with the given ids. -/
def Env.findAll (env : Env) : List Nat → Option (List Entry)
  | [] => some []
  | id :: ids =>
    match env.find id, env.findAll ids with
    | some a, some as => some (a :: as)
    | _, _ => none

/-- The color of the lemma `D` derived from the antecedents `ants`
(`colored_chain`): A if all antecedents are A-colored and the variables of
`D` occur in A, B likewise, and mixed otherwise.

The C++ tries an A-colored derivation first, by unit propagation over the
A-colored antecedents only, and a B-colored one next.  Unit propagation
reaches a conflict over a set of clauses iff it does so over a superset that
it uses only the clauses of, so the derivation that the C++ uses for a mixed
lemma is never all A-colored (or all B-colored) when the variables of the
lemma allow the color: `colorOf` of the chain that the C++ uses is the color
that the C++ gives the lemma. -/
def colorOf (L : Labels) (D : Clause) (ants : List Entry) : Color :=
  if ants.all (fun e => e.color == .A) && D.all (fun l => L.inA l.var) then .A
  else if ants.all (fun e => e.color == .B) && D.all (fun l => L.inB l.var) then .B
  else .mixed

/-- A choice of the chain for each lemma: the result of the trimming and
of the replay (`derive`).  These are a search, which the model does not
describe; the theorems hold for any choice, since `forward` checks the
chain that is chosen. -/
abbrev Pick := Nat → Env → Clause → List Nat → List Nat

/-- The entry of one clause of the proof.  A derived clause without a chain
(a tautology) gets none. -/
def stepItp (L : Labels) (pick : Pick) (env : Env) (id : Nat) : Step → Option Entry
  | .original k c => some ⟨c, originalItp L k c, k.color⟩
  | .derived c chain =>
    if chain = [] then none
    else
      match env.findAll (pick id env c chain) with
      | none => none
      | some ants =>
        let ps := ants.map fun e => (e.clause, e.itp)
        match colorOf L c ants with
        | .A => (forward (c.map Lit.neg) ps).map fun _ => ⟨c, originalItp L .A c, .A⟩
        | .B => (forward (c.map Lit.neg) ps).map fun _ => ⟨c, .const true, .B⟩
        | .mixed => (replayItp L c ps).map fun p => ⟨c, p, .mixed⟩

/-- The entries of all clauses of the proof, in the order in which they are
reported. -/
def run (L : Labels) (pick : Pick) : List (Nat × Step) → Env → Env
  | [], env => env
  | (id, s) :: rest, env =>
    match stepItp L pick env id s with
    | some r => run L pick rest ((id, r) :: env)
    | none => run L pick rest env

/-- `cadical_itpt::interpolant`: the partial interpolant of the empty
clause with id `emptyId`. -/
def interpolant (L : Labels) (pick : Pick) (proof : List (Nat × Step)) (emptyId : Nat) :
    Option Formula :=
  match (run L pick proof []).find emptyId with
  | some ⟨[], p, _⟩ => some p
  | _ => none

end Interpolation
