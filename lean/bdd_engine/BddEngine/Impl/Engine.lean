/-
Module: Implementation — the engine

Models the functions of `bdd_enginet` (src/ebmc/bdd_engine.cpp) that decide
properties:

  * `bdd_enginet::CTL`               -> `eval`, together with `andN`, `orN`,
                                        `xorN`, `xnorN`, `nandN`, `norN`,
                                        `neqF`, `iteF` and `condN` for the
                                        operators with more than two
                                        operands, or (`neqF`, `iteF`,
                                        `condN`) that `Formula` has no
                                        constructor of its own for
  * `bdd_enginet::check_CTL`         -> `checkCTL`
  * `bdd_enginet::check_AGp`         -> `agpFrontier` / `agpLoop` / `checkAGp` /
                                        `agpVerdict`
  * `bdd_enginet::needs_left_total`  -> `needsLeftTotal`
  * `bdd_model_checkert::dead_ends`  -> `deadEndsCode`
  * `bdd_enginet::reject_dead_ends`  -> `deadEndReachableCode`
  * `bdd_enginet::check_property`    -> `engine`, together with the call of
                                        `reject_dead_ends` before it
  * `bdd_enginet::FGp`, `FGp_conjunction`, `check_FGp_conjunction`,
    `check_states`                   -> `FGsym`, `evalItems`, `engineFG`,
                                        `checkStates`

The theorems about these functions are in `Proof.Engine`.
-/

import BddEngine.Impl.Frontier
import BddEngine.Spec.Verdict
import BddEngine.Spec.FG

namespace BddEngine

attribute [local instance] Classical.propDecidable

set_option linter.unusedVariables false

variable {S : Type} {A : Type}

/-! ### n-ary conjunction and disjunction

`bdd_enginet::CTL` folds `ID_and` starting from `mgr.True()` and `ID_or`
starting from `mgr.False()`; `check_AGp`, `check_CTL` and `reject_dead_ends`
fold the lists `initial_BDDs` and `transition_relation.constraint_conjuncts`
the same way. -/

def conjunction (l : List (StateSet S)) : StateSet S :=
  l.foldl (fun a b => a ∩ b) StateSet.univ

def disjunction (l : List (StateSet S)) : StateSet S :=
  l.foldl (fun a b => a ∪ b) StateSet.empty

/-! ### `bdd_enginet::CTL` -/

/-- An `ID_and` with operands `fs`, as a `Formula`.  `Formula.and` is binary;
the C++ folds the operands of an `ID_and` into `mgr.True()`:

    BDD result=mgr.True();
    for(const auto & op : expr.operands())
      result = result & CTL(op, mc);

`Proof.Engine.eval_andN` shows that `eval` of this formula is that fold. -/
def andN (fs : List (Formula A)) : Formula A := fs.foldl Formula.and Formula.tru

/-- An `ID_or` with operands `fs`, folded into `mgr.False()`; see `andN`. -/
def orN (fs : List (Formula A)) : Formula A := fs.foldl Formula.or Formula.fls

/-- The engine's recursive descent over a CTL formula.  The recursion is
structural on the formula, which is the termination argument for
`bdd_enginet::CTL`.

`iff` models the engine's `!(CTL(lhs)) ^ CTL(rhs)`, i.e. XNOR. -/
noncomputable def eval [Enumerated S] (R : S → S → Prop) (L : A → StateSet S) :
    Formula A → StateSet S
  | .tru => StateSet.univ
  | .fls => StateSet.empty
  | .atom a => L a
  | .not f => (eval R L f).compl
  | .and f g => eval R L f ∩ eval R L g
  | .or f g => eval R L f ∪ eval R L g
  | .implies f g => (eval R L f).compl ∪ eval R L g
  | .iff f g => fun s => (eval R L f s ↔ eval R L g s)
  | .EX f => pre R (eval R L f)
  | .EF f => EFsym R (eval R L f)
  | .EG f => EGsym R (eval R L f)
  | .AX f => AXsym R (eval R L f)
  | .AF f => AFsym R (eval R L f)
  | .AG f => AGsym R (eval R L f)
  | .EU f g => EUsym R (eval R L f) (eval R L g)
  | .AU f g => AUsym R (eval R L f) (eval R L g)
  | .ER f g => ERsym R (eval R L f) (eval R L g)
  | .AR f g => ARsym R (eval R L f) (eval R L g)

/-! ### `bdd_enginet::CTL`: Boolean `ID_notequal`, `ID_xor`, `ID_xnor`,
`ID_nand`, `ID_nor`, `ID_if`, `ID_cond`

None of these need a new `Formula` constructor or a new case of `eval`:
each is defined, here, directly in terms of `.not`, `.iff`, `.and`, `.or`
(for `neqF`, `xorN`, `xnorN`, `nandN`, `norN`) or of those plus `iteF` (for
`condN`),
so `eval`'s existing equations already compute them, and `Proof.CTL.sat`'s
induction over `Formula` already covers every formula built with them. -/

/-- An `ID_notequal` whose operands are Boolean:

    return CTL(to_binary_expr(expr).lhs(), mc) ^
           CTL(to_binary_expr(expr).rhs(), mc);

i.e. the negation of the `ID_equal` case, which `Formula.iff` models.
`Proof.Engine.eval_neqF` shows that `eval` of this formula is
`StateSet.xor`. -/
def neqF (f g : Formula A) : Formula A := .not (.iff f g)

/-- An `ID_xor` with operands `fs`, folded into `mgr.False()` via `^`:

    BDD result = mgr.False();
    for(const auto &op : expr.operands())
      result = result ^ CTL(op, mc);
    return result;

`Proof.Engine.eval_xorN` shows that `eval` of this formula is the same fold,
over `StateSet.xor`. -/
def xorN (fs : List (Formula A)) : Formula A :=
  fs.foldl (fun a b => .not (.iff a b)) Formula.fls

/-- An `ID_xnor` with operands `fs`: the same fold as `xorN`, negated:

    BDD result = mgr.False();
    for(const auto &op : expr.operands())
      result = result ^ CTL(op, mc);
    return !result; -/
def xnorN (fs : List (Formula A)) : Formula A := .not (xorN fs)

/-- An `ID_nand` with operands `fs`: `andN`, negated:

    BDD result = mgr.True();
    for(const auto &op : expr.operands())
      result = result & CTL(op, mc);
    return !result; -/
def nandN (fs : List (Formula A)) : Formula A := .not (andN fs)

/-- An `ID_nor` with operands `fs`: `orN`, negated:

    BDD result = mgr.False();
    for(const auto &op : expr.operands())
      result = result | CTL(op, mc);
    return !result; -/
def norN (fs : List (Formula A)) : Formula A := .not (orN fs)

/-- `ID_if`, i.e. `cond ? true_case : false_case`:

    BDD cond = CTL(if_expr.cond(), mc);
    BDD then_bdd = CTL(if_expr.true_case(), mc);
    BDD else_bdd = CTL(if_expr.false_case(), mc);
    return (cond & then_bdd) | ((!cond) & else_bdd);

Named `iteF`, not `ite`, so it does not clash with the `if`-`then`-`else`
notation (`ite`) that the rest of this development, like most Lean proofs,
uses throughout. -/
def iteF (c t e : Formula A) : Formula A := .or (.and c t) (.and (.not c) e)

/-- An `ID_cond`, i.e. a chain of condition/value pairs with a default
value last:

    BDD result = CTL(operands.back(), mc);
    for(std::size_t i = operands.size() - 2; i > 0; i -= 2)
    {
      BDD cond = CTL(operands[i - 2], mc);
      BDD value = CTL(operands[i - 1], mc);
      result = (cond & value) | ((!cond) & result);
    }
    return result;

which is `iteF` chained from the right, with `default` as the base case;
`pairs` lists the `(cond, value)` pairs in the order the C++ loop produces
them, from the first pair to the last. -/
def condN (pairs : List (Formula A × Formula A)) (default : Formula A) :
    Formula A :=
  pairs.foldr (fun p acc => iteF p.1 p.2 acc) default

/-! ### `bdd_enginet::check_CTL` -/

/-- Models

    check_states(property, CTL(property.normalized_expr, model_checker));

    where `check_states(property, f)` is

    BDD intersection = !f;
    for(const auto &i : initial_BDDs) intersection = intersection & i;
    for(const auto &c : constraint_conjuncts) intersection = intersection & c;
    if(intersection.is_false()) proved else refuted

    which is `checkStates` applied to `eval φ`. -/
noncomputable def checkCTL [Enumerated S] (R : S → S → Prop)
    (L : A → StateSet S) (initial constraints : List (StateSet S))
    (φ : Formula A) : Verdict :=
  if conjunction ((eval R L φ).compl :: (initial ++ constraints)) = StateSet.empty
  then Verdict.proved
  else Verdict.refuted

/-! ### `bdd_enginet::check_AGp` -/

/-- The outcome of `check_AGp`: `found k` is the call `found(k)`, which
passes `k` to `compute_counterexample` as the number of states of the
counterexample; `saturated` is the call `saturated()`. -/
inductive AGpResult where
  | found (states : Nat)
  | saturated
deriving DecidableEq, Repr

/-- What `check_AGp` leaves to heuristics and to the BDD package, as
arbitrary choices: every theorem holds for all of them.

* `restrict` is `bdd_options.frontier_restrict`, and `rc` is
  `mgr.restrict_care`;
* `forward i` is `step_forward` in the iteration in which
  `forward_steps + backward_steps = i`.  The C++ computes it from `direction`
  and from the work counters `forward_work`/`backward_work`, which count BDD
  operations and are not modelled.  Every run of the C++ makes some sequence
  of choices, and the model with that sequence makes the same steps, so a
  theorem for every `forward` covers `FORWARD`, `BACKWARD` and
  `BIDIRECTIONAL` alike;
* `abandons i` is the number of iterations abandoned (the image step threw
  `budget_exceededt`) after the `i`-th completed step, before the next one
  is completed, i.e. while `forward_steps + backward_steps = i`.  It is
  always `0` for `FORWARD` and `BACKWARD`, which run without a budget.  That
  it is a number, i.e. that the step is completed after finitely many
  abandons, is assumption A12 in README.md: the C++ argues it from the
  budgets growing geometrically.  The direction of an abandoned iteration
  does not matter, since it changes nothing but the work counters. -/
structure AGpChoices (S : Type) where
  restrict : Bool
  rc : RestrictCare S
  forward : Nat → Bool
  abandons : Nat → Nat

/-- The new frontier of one side, `next & !reached`, where `next` is the
`image` lambda of `check_AGp` applied to the side's frontier and reached
states:

    auto image = [&](const BDD &frontier, const BDD &reached, bool is_forward)
    {
      BDD from = bdd_options.frontier_restrict
                   ? mgr.restrict_care(frontier, frontier | !reached)
                   : frontier;
      return is_forward ? model_checker.post(from) : model_checker.EX(from);
    };

`img` is `post R` for the forward side and `pre R` for the backward side. -/
def agpFrontier (img : StateSet S → StateSet S) (restrict : Bool) (rc : RestrictCare S)
    (frontier reached : StateSet S) : StateSet S :=
  img (fromSet restrict rc frontier reached) ∩ reached.compl

/-- Models the `while(true)` loop of `check_AGp`:

    while(true)
    {
      bool step_forward = ...;   // the oracle `ch.forward`
      ...
      BDD next;
      try
      {
        if(bounded)
          mgr.set_step_limit(steps_before + budget);
        next = step_forward ? image(forward_frontier, forward, true)
                            : image(backward_frontier, backward, false);
        mgr.set_step_limit(std::numeric_limits<std::size_t>::max());
      }
      catch(const hw_bdd_mgrt::budget_exceededt &)
      {
        mgr.set_step_limit(std::numeric_limits<std::size_t>::max());
        work = std::max(work, other_work) + budget;
        continue;               // abandoned: `a + 1`, the oracle `ch.abandons`
      }

      work += mgr.number_of_steps() - steps_before;

      if(step_forward)
      {
        forward_frontier = next & !forward;
        forward_steps++;
        if(forward_frontier.is_false())
          return saturated();
        forward = forward | forward_frontier;
        if(!(forward_frontier & backward).is_false())
          return found(forward_steps + backward_steps + 1);
      }
      else
      {
        BDD next = image(backward_frontier, backward, false);
        backward_frontier = next & !backward;
        backward_steps++;
        if(backward_frontier.is_false())
          return saturated();
        backward = backward | backward_frontier;
        if(!(backward_frontier & forward).is_false())
          return found(forward_steps + backward_steps + 1);
      }
    }

`F`, `Ff`, `B`, `Bf`, `fs`, `bs` are `forward`, `forward_frontier`,
`backward`, `backward_frontier`, `forward_steps` and `backward_steps`; `a`
is the number of iterations still to be abandoned before the next step is
completed.  An abandoned iteration leaves everything but the work counters
unchanged.
The forward image `model_checker.post` is `post R` and `model_checker.EX` is
`pre R`; `Proof.EX` shows that the C++ functions compute these for
`R = netlistR`.  Lean accepts the definition with the lexicographic measure
`(card F.compl + card B.compl, a)`: a completed iteration that does not
return adds a state to one of the two sets, and an abandoned one decreases
`a`. -/
noncomputable def agpLoop [Enumerated S] (R : S → S → Prop) (ch : AGpChoices S)
    (F Ff B Bf : StateSet S) (fs bs a : Nat) : AGpResult :=
  match a with
  | a + 1 => agpLoop R ch F Ff B Bf fs bs a
  | 0 =>
  if ch.forward (fs + bs) then
    if h : agpFrontier (post R) ch.restrict ch.rc Ff F = StateSet.empty then
      AGpResult.saturated
    else if agpFrontier (post R) ch.restrict ch.rc Ff F ∩ B ≠ StateSet.empty then
      AGpResult.found (fs + 1 + bs + 1)
    else
      agpLoop R ch (F ∪ agpFrontier (post R) ch.restrict ch.rc Ff F)
        (agpFrontier (post R) ch.restrict ch.rc Ff F) B Bf (fs + 1) bs
        (ch.abandons (fs + 1 + bs))
  else
    if h : agpFrontier (pre R) ch.restrict ch.rc Bf B = StateSet.empty then
      AGpResult.saturated
    else if agpFrontier (pre R) ch.restrict ch.rc Bf B ∩ F ≠ StateSet.empty then
      AGpResult.found (fs + (bs + 1) + 1)
    else
      agpLoop R ch F Ff (B ∪ agpFrontier (pre R) ch.restrict ch.rc Bf B)
        (agpFrontier (pre R) ch.restrict ch.rc Bf B) fs (bs + 1)
        (ch.abandons (fs + (bs + 1)))
termination_by (card F.compl + card B.compl, a)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · obtain ⟨s, hs⟩ := StateSet.ne_empty_iff.1 h
    have := card_compl_union_lt (x := F) hs hs.2
    exact Prod.Lex.left _ _ (by omega)
  · obtain ⟨s, hs⟩ := StateSet.ne_empty_iff.1 h
    have := card_compl_union_lt (x := B) hs hs.2
    exact Prod.Lex.left _ _ (by omega)

/-- `check_AGp`, from the bad states and the initial states:

    BDD bad = (!p) & model_checker.constraints();

    BDD initial = mgr.True();
    for(const auto &i : initial_BDDs)
      initial = initial & i;

    BDD forward = initial, forward_frontier = initial;
    BDD backward = bad, backward_frontier = bad;
    unsigned forward_steps = 0, backward_steps = 0;

    if(!(initial & bad).is_false())
      return found(1);

    while(true) ...

Unlike `check_CTL`, the initial states are not conjoined with the
constraints.  For a netlist this makes no difference unless the
initial-state predicate reads the inputs: every state that a path reaches
satisfies the constraints up to the choice of inputs
(`Proof.Netlist.reach_in_constraint`). -/
noncomputable def checkAGp [Enumerated S] (R : S → S → Prop)
    (L : A → StateSet S) (initial constraints : List (StateSet S))
    (ch : AGpChoices S) (p : Formula A) : AGpResult :=
  if conjunction initial ∩ ((eval R L p).compl ∩ conjunction constraints) ≠ StateSet.empty
  then AGpResult.found 1
  else
    agpLoop R ch (conjunction initial) (conjunction initial)
      ((eval R L p).compl ∩ conjunction constraints)
      ((eval R L p).compl ∩ conjunction constraints) 0 0 (ch.abandons 0)

/-- How `check_AGp` maps the loop outcome to a verdict: the mapping is
inverted for `property.is_exists_path()`, i.e. for SVA `cover` properties,
which `normalize_property` turns into `always !q`. -/
def agpVerdict (existsPath : Bool) : AGpResult → Verdict
  | .found _ => if existsPath then Verdict.proved else Verdict.refuted
  | .saturated => if existsPath then Verdict.refuted else Verdict.proved

/-! ### Dispatch: `is_AGp`, `needs_left_total`, `reject_dead_ends` -/

/-- `!has_temporal_operator(expr)`. -/
def temporalFree : Formula A → Bool
  | .tru | .fls | .atom _ => true
  | .not f => temporalFree f
  | .and f g | .or f g | .implies f g | .iff f g => temporalFree f && temporalFree g
  | _ => false

/-- `is_AGp(expr)` (src/temporal-logic/ctl.cpp), returning the operand. -/
def isAGp : Formula A → Option (Formula A)
  | .AG p => if temporalFree p then some p else none
  | _ => none

/-- The recursive lambda `rec` in `bdd_enginet::needs_left_total`: does the
formula contain `EF`, `AG`, `EU`, `AU`, `ER` or `AR`? -/
def needsRec : Formula A → Bool
  | .tru | .fls | .atom _ => false
  | .not f | .EX f | .AX f | .EG f | .AF f => needsRec f
  | .and f g | .or f g | .implies f g | .iff f g => needsRec f || needsRec g
  | .EF _ | .AG _ | .EU _ _ | .AU _ _ | .ER _ _ | .AR _ _ => true

/-- `bdd_enginet::needs_left_total`: false for a top-level `AG p`, otherwise
`rec`. -/
def needsLeftTotal (φ : Formula A) : Bool :=
  match isAGp φ with
  | some _ => false
  | none => needsRec φ

/-- `bdd_model_checkert::dead_ends`:

    hw_bddt valid = project_inputs(constraint_conjunction);
    return valid & !EX(mgr.True());

`valid` is passed in; for a netlist it is `Impl.Netlist.validCode`. -/
def deadEndsCode (R : S → S → Prop) (valid : StateSet S) : StateSet S :=
  valid ∩ (pre R StateSet.univ).compl

/-- The test in `bdd_enginet::reject_dead_ends`:

    BDD reachable_dead_ends = model_checker.EF(dead_ends);
    for(const auto &i : initial_BDDs) reachable_dead_ends &= i;
    for(const auto &c : constraint_conjuncts) reachable_dead_ends &= c;
    if(reachable_dead_ends.is_false()) return;   // no failure

The early `if(dead_ends.is_false()) return;` is an optimisation: `EF` of the
empty set is empty. -/
noncomputable def deadEndReachableCode [Enumerated S] (R : S → S → Prop)
    (valid : StateSet S) (initial constraints : List (StateSet S)) : Prop :=
  conjunction (EFsym R (deadEndsCode R valid) :: (initial ++ constraints)) ≠
    StateSet.empty

/-- The verdict for one property: `reject_dead_ends` runs first and marks
the property as failed if it needs left-totality and a dead end is reachable;
otherwise `check_property` dispatches to `check_AGp` or `check_CTL`. -/
noncomputable def engine [Enumerated S] (R : S → S → Prop) (L : A → StateSet S)
    (initial constraints : List (StateSet S)) (valid : StateSet S)
    (ch : AGpChoices S) (existsPath : Bool) (φ : Formula A) : Verdict :=
  if needsLeftTotal φ = true ∧ deadEndReachableCode R valid initial constraints
  then Verdict.failure
  else
    match isAGp φ with
    | some p => agpVerdict existsPath (checkAGp R L initial constraints ch p)
    | none => checkCTL R L initial constraints φ

/-! ### `F G p`: `bdd_enginet::check_FGp_conjunction`

A property that `is_FGp_conjunction` accepts is `F G p`, or a conjunction
with at least one `F G p` conjunct and otherwise CTL conjuncts.  `check_property`
dispatches to it after `is_AGp` and `is_CTL` fail.  It differs from
`check_CTL` only in the BDD it computes; the final test is the shared
`check_states`. -/

/-- `bdd_enginet::check_states`, the test that `check_CTL` and
`check_FGp_conjunction` share, for the set `f` of states that satisfy the
property:

    BDD intersection = !f;
    for(const auto &i : initial_BDDs) intersection = intersection & i;
    for(const auto &c : constraint_conjuncts) intersection = intersection & c;
    if(intersection.is_false()) proved else refuted -/
noncomputable def checkStates (initial constraints : List (StateSet S))
    (f : StateSet S) : Verdict :=
  if conjunction (f.compl :: (initial ++ constraints)) = StateSet.empty
  then Verdict.proved
  else Verdict.refuted

/-- `bdd_enginet::FGp`, for the BDD `p` of the state predicate, with the
earlier `EG_fair` (`EGfairsym`):

    return !mc.EG_fair(mgr.True(), {!CTL(p, mc)});

`F G p` holds on all paths iff no path has `!p` infinitely often.  The
current `FGp` is `Impl.Liveness.FGcode`; for `p` that does not depend on the
inputs it is this function for `R = netlistR N`
(`Proof.LivenessEngine.FGcode_eq_FGsym`). -/
noncomputable def FGsym [Enumerated S] (R : S → S → Prop) (p : StateSet S) :
    StateSet S :=
  (EGfairsym R StateSet.univ [p.compl]).compl

/-- The BDD of one conjunct: `FGp(op)` for `F G p`, `CTL(op)` otherwise. -/
noncomputable def evalItem [Enumerated S] (R : S → S → Prop) (L : A → StateSet S) :
    FGItem A → StateSet S
  | .fg p => FGsym R (eval R L p)
  | .ctl f => eval R L f

/-- `bdd_enginet::FGp_conjunction`:

    BDD result = mgr.True();
    for(const auto &op : expr.operands())
      result = result & (is_FGp(op) ? FGp(to_F_expr(op), mc) : CTL(op, mc));

For an expression that is `F G p` itself the C++ returns `FGp` directly, which
is the same as the fold over the singleton list. -/
noncomputable def evalItems [Enumerated S] (R : S → S → Prop) (L : A → StateSet S)
    (items : List (FGItem A)) : StateSet S :=
  conjunction (items.map (evalItem R L))

/-- `needs_left_total` for such a property: its `rec` looks into every
operand, so it is the disjunction over the conjuncts.  (The expression is not
`AG p`, so there is no `is_AGp` exemption.) -/
def needsLeftTotalItems (items : List (FGItem A)) : Bool :=
  items.any fun it => needsRec it.formula

/-- The verdict for such a property: `reject_dead_ends` first, then
`check_FGp_conjunction`. -/
noncomputable def engineFG [Enumerated S] (R : S → S → Prop) (L : A → StateSet S)
    (initial constraints : List (StateSet S)) (valid : StateSet S)
    (items : List (FGItem A)) : Verdict :=
  if needsLeftTotalItems items = true ∧
      deadEndReachableCode R valid initial constraints
  then Verdict.failure
  else checkStates initial constraints (evalItems R L items)

end BddEngine
