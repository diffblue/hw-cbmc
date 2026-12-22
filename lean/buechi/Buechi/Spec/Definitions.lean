/-
Module: Specification — paths, automata and products

Ordinary mathematical definitions of infinite paths, transition systems,
state-based Büchi automata, runs, acceptance and synchronous products.
Nothing here models code; `Impl/` relates the C++ to these notions.
-/

namespace Buechi

/-- An infinite path. -/
abbrev Path (S : Type) := Nat → S

/-- A transition system with a predicate of initial states. -/
structure TransitionSystem (S : Type) where
  init : S → Prop
  step : S → S → Prop

/-- `π` is an infinite path of `system`. -/
def IsPath (system : TransitionSystem S) (π : Path S) : Prop :=
  system.init (π 0) ∧ ∀ n, system.step (π n) (π (n + 1))

/-- A state-based nondeterministic Büchi automaton.  The transition reads the
current letter. -/
structure Automaton (Letter State : Type) where
  init : State → Prop
  step : State → Letter → State → Prop
  accepting : State → Prop

/-- `states` contains the initial states, and every state in it has, for
every input letter, a successor that is again in `states`. -/
def CompleteOn (automaton : Automaton Letter State)
    (states : State → Prop) : Prop :=
  (∀ state, automaton.init state → states state) ∧
    ∀ state, states state → ∀ letter,
      ∃ next, states next ∧ automaton.step state letter next

/-- The automaton is complete: the states it can reach from its initial
states have a successor for every input letter.  The states are not
required to be all inhabitants of `State`: an automaton whose states are
numbers, such as the HOA automaton, has no transitions from numbers that
are not states. -/
def Complete (automaton : Automaton Letter State) : Prop :=
  ∃ states, CompleteOn automaton states

/-- The automaton has an initial state. -/
def HasInitial (automaton : Automaton Letter State) : Prop :=
  ∃ state, automaton.init state

/-- `run` is an automaton run over `word`. -/
def IsRun (automaton : Automaton Letter State)
    (word : Path Letter) (run : Path State) : Prop :=
  automaton.init (run 0) ∧
    ∀ n, automaton.step (run n) (word n) (run (n + 1))

/-- A predicate holds infinitely often. -/
def InfinitelyOften (p : Nat → Prop) : Prop :=
  ∀ n, ∃ m, n ≤ m ∧ p m

/-- From some position onwards, a predicate always holds. -/
def EventuallyAlways (p : Nat → Prop) : Prop :=
  ∃ n, ∀ m, n ≤ m → p m

/-- The Büchi automaton accepts a word when it has an accepting run. -/
def Accepts (automaton : Automaton Letter State) (word : Path Letter) : Prop :=
  ∃ run, IsRun automaton word run ∧
    InfinitelyOften (fun n => automaton.accepting (run n))

/-- The synchronous product used by automata-based model checking.  The
automaton reads the current state of the system. -/
def product (system : TransitionSystem S) (automaton : Automaton S Q) :
    TransitionSystem (S × Q) where
  init state := system.init state.1 ∧ automaton.init state.2
  step source target :=
    system.step source.1 target.1 ∧
      automaton.step source.2 source.1 target.2

/-- Projection of a product path onto the transition system. -/
def systemPath (path : Path (S × Q)) : Path S := fun n => (path n).1

/-- Projection of a product path onto the automaton run. -/
def automatonRun (path : Path (S × Q)) : Path Q := fun n => (path n).2

/-- Pair a system path and an automaton run into a product path. -/
def pairPath (word : Path S) (run : Path Q) : Path (S × Q) :=
  fun n => (word n, run n)

end Buechi
