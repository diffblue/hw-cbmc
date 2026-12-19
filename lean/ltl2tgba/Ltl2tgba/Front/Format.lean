/-
Module: Front end — FORMAT strings of `--name` and `--output`

Spot's `ltl2tgba` names each automaton, and each output file, by
expanding a FORMAT string (`bin/common_aoutput.cc`, `spot/misc/formater.cc`,
`spot/twaalgos/stats.cc` in Spot 2.16.3).  This module reproduces that
expansion for one translated formula:

* `%f` the formula (as our `name:` line prints it), `%F` the input file
  name, `%L` the line in it (0 for `-f`), `%l` the 0-based serial number,
  `%m` the automaton's name (empty while the name itself is computed),
  `%<` and `%>` (empty: no CSV input), `%%` a `%`;
* statistics of the automaton: `%s`, `%e`, `%t` (reachable states, edges,
  transitions; `[a]` all, `[u]` unreachable), `%a` (acceptance sets),
  `%c` (SCCs, with Spot's filters, for any acceptance condition), `%d`,
  `%n`, `%p` (deterministic, nondeterministic states, complete), `%g`
  (acceptance condition or its name, as Spot prints them for the
  condition it reads from our HOA, `Front/SpotAcc.lean`), `%u` (universal branching, always 0 here), `%x` (atomic
  propositions), `%h` (the automaton in HOA, one line);
* `"…"` puts the expansion in CSV double quotes, as Spot does;
* any other `%c` is copied, as Spot does for escapes it does not declare.

Spot's timing escapes `%r`, `%R` and the accepting word `%w` are rejected
(`unsupportedEscape`): we cannot print the same value.  Errors use Spot's
messages.  The statistics are computed from the printed automaton.  This
file is trusted and tested against Spot.
-/

import Ltl2tgba.Front.Print
import Ltl2tgba.Impl.Bdd
import Ltl2tgba.Impl.Generic

namespace Ltl2tgba
namespace Fmt

/-! ## Labels: satisfiability and model counts

Labels are converted to the ordered decision trees of `Impl/Bdd.lean`,
which are canonical: a label is satisfiable when its tree is not `ff`,
valid when it is `tt`. -/

/-- The decision tree of a label. -/
def toBdd : Label → Bdd
  | .tt => .tt
  | .ff => .ff
  | .ap i => Bdd.lit i true
  | .not a => (toBdd a).not
  | .and a b => (toBdd a).and (toBdd b)
  | .or a b => (toBdd a).or (toBdd b)

/-- The number of valuations of the propositions `i … n-1` satisfying an
ordered tree whose propositions are among them. -/
def bddCount (n : Nat) : Bdd → Nat → Nat
  | .tt, i => 2 ^ (n - i)
  | .ff, _ => 0
  | .node v lo hi, i => 2 ^ (v - i) * (bddCount n lo (v + 1) + bddCount n hi (v + 1))

/-- Whether `l` is satisfiable. -/
def lsat (l : Label) : Bool := toBdd l != .ff

/-- Whether `l` is valid. -/
def lvalid (l : Label) : Bool := toBdd l == .tt

/-- The disjunction of some labels. -/
def disj (ls : List Label) : Label := ls.foldl .or .ff

/-! ## Graph helpers -/

/-- Depth-first search state: visited nodes, post-order, stack of nodes
with their successors still to visit. -/
structure Dfs where
  seen : Array Bool
  order : Array Nat
  stack : List (Nat × List Nat)

/-- Run the search until the stack is empty (or `fuel` steps). -/
def Dfs.run (g : Array (List Nat)) : Nat → Dfs → Dfs
  | 0, s => s
  | fuel + 1, s =>
      match s.stack with
      | [] => s
      | (v, []) :: rest => Dfs.run g fuel { s with order := s.order.push v, stack := rest }
      | (v, w :: ws) :: rest =>
          if s.seen.getD w true then Dfs.run g fuel { s with stack := (v, ws) :: rest }
          else
            Dfs.run g fuel
              { s with seen := s.seen.set! w true, stack := (w, g.getD w []) :: (v, ws) :: rest }

/-- The number of edges of a graph. -/
def edgeCount (g : Array (List Nat)) : Nat := g.foldl (fun n l => n + l.length) 0

/-- Post-order of the nodes reachable from `roots`, and the visited set. -/
def postOrder (g : Array (List Nat)) (roots : List Nat) : Dfs :=
  let fuel := g.size + edgeCount g + 1
  roots.foldl (fun s r =>
    if s.seen.getD r true then s
    else Dfs.run g fuel { s with seen := s.seen.set! r true, stack := [(r, g.getD r [])] })
    { seen := Array.replicate g.size false, order := #[], stack := [] }

/-- Give component `k` to the unassigned allowed nodes reachable in `rg`. -/
def assign (rg : Array (List Nat)) (k : Nat) :
    Nat → List Nat → Array (Option Nat) → Array (Option Nat)
  | 0, _, c => c
  | _, [], c => c
  | fuel + 1, v :: st, c =>
      match c.getD v (some 0) with
      | some _ => assign rg k fuel st c
      | none => assign rg k fuel (rg.getD v [] ++ st) (c.set! v (some k))

/-- Strongly connected components of the part of `g` reachable from
`roots` (Kosaraju): the component of each node (`none` when unreached)
and their number. -/
def sccs (g : Array (List Nat)) (roots : List Nat) : Array (Option Nat) × Nat :=
  let d := postOrder g roots
  let n := g.size
  let rg : Array (List Nat) :=
    (List.range n).foldl (fun rg v =>
      if d.seen.getD v false then
        (g.getD v []).foldl (fun rg w => if w < n then rg.modify w (v :: ·) else rg) rg
      else rg) (Array.replicate n [])
  -- unreached nodes are marked by a component that is never counted
  let init : Array (Option Nat) :=
    (Array.range n).map fun v => if d.seen.getD v false then none else some n
  let fuel := n + edgeCount g + 2
  d.order.toList.reverse.foldl (fun (c, k) v =>
    match c.getD v (some n) with
    | some _ => (c, k)
    | none => (assign rg k fuel [v] c, k + 1)) (init, 0)
  |> fun (c, k) => (c.map fun o => o.bind fun i => if i = n then none else some i, k)

/-! ## Automaton statistics -/

/-- Successor lists. -/
def autSuccs (A : Aut) : Array (List Nat) := (A.edges.map (·.map (·.dst))).toArray

/-- Marks of an edge leaving `q`, with state marks counted on it. -/
def autEdgeMarks (A : Aut) (q : Nat) (e : Edge) : List Nat :=
  (e.marks ++ A.marksOf q).eraseDups.mergeSort

/-- The states reachable from the start state. -/
def autReachable (A : Aut) : List Nat :=
  let d := postOrder (autSuccs A) [A.start]
  (List.range A.numStates).filter (d.seen.getD · false)

/-- The number of letters (valuations of all propositions) on an edge. -/
def autLetters (A : Aut) (e : Edge) : Nat := bddCount A.aps.length (toBdd e.label) 0

/-- Whether state `q` has two edges with intersecting labels. -/
def autNondetState (A : Aut) (q : Nat) : Bool :=
  let rec go : List Edge → Bool
    | [] => false
    | e :: es => es.any (fun f => lsat (.and e.label f.label)) || go es
  go (A.out q)

/-- Whether every valuation has an edge from `q`. -/
def autCompleteState (A : Aut) (q : Nat) : Bool :=
  !(A.out q).isEmpty && lvalid (disj ((A.out q).map (·.label)))

/-- The Spot SCC predicates, for one SCC given by its states. -/
structure SccInfo where
  trivial : Bool
  accepting : Bool
  complete : Bool
  /-- the number of distinct mark sets on inner edges -/
  markSets : Nat
  /-- some cycle misses an acceptance set (computed only when asked) -/
  rejectingCycle : Unit → Bool

/-- The disjunctive normal form of a condition: each disjunct lists the
sets that must be visited finitely often and those visited infinitely
often. -/
def accDnf : AccCond → List (List Nat × List Nat)
  | .t => [([], [])]
  | .f => []
  | .inf i => [([], [i])]
  | .fin i => [([i], [])]
  | .or a b => accDnf a ++ accDnf b
  | .and a b => (accDnf a).flatMap fun (f1, i1) => (accDnf b).map fun (f2, i2) => (f1 ++ f2, i1 ++ i2)

/-- Whether the SCC `cs` has a cycle on which the condition `acc` holds
(Spot's `generic_emptiness_check_for_scc`, negated): for some disjunct,
the inner edges without its `Fin` sets have a strongly connected part
with an edge inside it, whose edges inside it carry all its `Inf` sets;
`pos q` is the position of `q` in `cs`. -/
def autCycleSat (A : Aut) (inC : Nat → Bool) (pos : Array Nat) (cs : Array Nat)
    (acc : AccCond) : Bool :=
  (accDnf acc).any fun (fs, is) =>
    let es : List (Nat × Nat × List Nat) := (List.range cs.size).flatMap fun j =>
      let q := cs.getD j 0
      ((A.out q).filterMap fun e =>
        let ms := autEdgeMarks A q e
        if inC e.dst && !ms.any fs.contains then some (j, pos.getD e.dst 0, ms) else none)
    let g : Array (List Nat) := es.foldl (fun g (j, d, _) => g.modify j (· ++ [d]))
      (Array.replicate cs.size [])
    let (comp, k) := sccs g (List.range cs.size)
    -- for each part: whether it has an edge inside, and the sets on those edges
    let parts := es.foldl (fun (a : Array (Bool × List Nat)) (j, d, ms) =>
      match comp.getD j none, comp.getD d none with
      | some x, some y => if x == y then a.modify x fun (_, s) => (true, s ++ ms) else a
      | _, _ => a) (Array.replicate k (false, []))
    parts.any fun (inner, s) => inner && is.all s.contains

/-- The facts about one SCC that Spot's `%c` filters use. -/
def autSccInfo (A : Aut) (inC : Nat → Bool) (pos : Array Nat) (cs : Array Nat) : SccInfo :=
  let inner := cs.toList.flatMap fun q => ((A.out q).filter (inC ·.dst)).map (q, ·)
  let trivial := cs.size == 1 && !((A.out (cs.getD 0 0)).any (·.dst == cs.getD 0 0))
  let marks := inner.map fun (q, e) => autEdgeMarks A q e
  let accepting := !trivial && autCycleSat A inC pos cs A.acc
  { trivial, accepting
    complete := cs.all fun q =>
      !(A.out q).isEmpty && lvalid (disj (((A.out q).filter (inC ·.dst)).map (·.label)))
    markSets := marks.eraseDups.length
    rejectingCycle := fun _ => !trivial && autCycleSat A inC pos cs A.acc.neg }

/-- The SCCs of the reachable part: the component of each state and the
states of each component. -/
def autSccs (A : Aut) : Array (Option Nat) × Array (Array Nat) :=
  let (comp, k) := sccs (autSuccs A) [A.start]
  let members := (List.range A.numStates).foldl (fun m q =>
    match comp.getD q none with
    | some c => m.modify c (·.push q)
    | none => m) (Array.replicate k #[])
  (comp, members)

/-! ## Spot's `strverscmp` (glibc), used to sort `%x` -/

/-- Whether a byte is an ASCII digit. -/
def isDig (c : UInt8) : Bool := c ≥ 48 && c ≤ 57

/-- glibc's character class: 0 other, 1 non-zero digit, 2 zero. -/
def cls (c : UInt8) : Nat := (if c == 48 then 1 else 0) + (if isDig c then 1 else 0)

/-- `next_state` of glibc's `strverscmp`. -/
def nextState : Array Nat := #[0, 3, 9, 0, 3, 3, 0, 6, 6, 0, 6, 9]

/-- `result_type` of glibc's `strverscmp`; 2 is CMP, 3 is LEN. -/
def resultType : Array Int :=
  #[2, 2, 2, 2, 3, 2, 2, 2, 2,
    2, -1, -1, 1, 3, 3, 1, 3, 3,
    2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 1, 1, -1, 2, 2, -1, 2, 2]

/-- The LEN case: compare the lengths of the digit runs. -/
def svLen : Nat → List UInt8 → List UInt8 → Int → Int
  | 0, _, _, diff => diff
  | fuel + 1, p1, p2, diff =>
      if isDig (p1.headD 0) then
        if !isDig (p2.headD 0) then 1 else svLen fuel p1.tail p2.tail diff
      else if isDig (p2.headD 0) then -1 else diff

/-- The main loop; `p1`, `p2` are the bytes after `c1`, `c2`. -/
def svGo : Nat → Nat → UInt8 → UInt8 → List UInt8 → List UInt8 → Int
  | 0, _, _, _, _, _ => 0
  | fuel + 1, st, c1, c2, p1, p2 =>
      if c1 == c2 then
        if c1 == 0 then 0
        else
          let c1' := p1.headD 0
          svGo fuel (nextState.getD st 0 + cls c1') c1' (p2.headD 0) p1.tail p2.tail
      else
        let diff : Int := (c1.toNat : Int) - (c2.toNat : Int)
        match resultType.getD (st * 3 + cls c2) 2 with
        | 2 => diff
        | 3 => svLen (p1.length + 1) p1 p2 diff
        | r => r

/-- glibc's `strverscmp` on the UTF-8 bytes of two strings. -/
def strverscmp (a b : String) : Int :=
  let x := a.toUTF8.toList
  let y := b.toUTF8.toList
  svGo (x.length + 2) (cls (x.headD 0)) (x.headD 0) (y.headD 0) x.tail y.tail

/-! ## Escapes -/

/-- What a FORMAT string can refer to. -/
structure Input where
  /-- the formula, as the `name:` line prints it -/
  formula : String
  file : String
  line : Nat
  index : Nat
  aut : Aut
  /-- `-C` was given (the HOA `complete` property) -/
  complete : Bool
  /-- the automaton's name; `none` while the name is being computed -/
  name : Option String
  /-- `-p` was given (the HOA `colored` property) -/
  colored : Bool := false

/-- CSV (RFC 4180) escaping: double every `"`. -/
def escapeCsv (s : String) : String :=
  s.foldl (fun acc c => if c == '"' then acc ++ "\"\"" else acc.push c) ""

/-- C-style escaping of `\`, `"` and newlines (Spot's `escape_str`). -/
def escapeC (s : String) : String :=
  s.foldl (fun acc c =>
    if c == '\\' then acc ++ "\\\\"
    else if c == '"' then acc ++ "\\\""
    else if c == '\n' then acc ++ "\\n"
    else acc.push c) ""

/-- The text `%[ARG]c` of an escape, for messages. -/
def escText (c : Char) (arg : List Char) : String := "%[" ++ String.ofList arg ++ "]" ++ c.toString

/-- The escapes that are rejected, with what they mean in Spot. -/
def unsupportedEscape (c : Char) : Option String :=
  match c with
  | 'r' => some "wall-clock time"
  | 'R' => some "CPU time"
  | 'w' => some "an accepting word"
  | _ => none

/-- `%s`, `%e`, `%t`: reachable, all, or unreachable count. -/
def size (c : Char) (arg : Option (List Char)) (reach all : Nat) : Except String String :=
  match arg with
  | none | some ['r'] => .ok (toString reach)
  | some ['a'] => .ok (toString all)
  | some ['u'] => .ok (toString (all - reach))
  | some a => .error s!"while processing {escText c a}, only [a], [r], or [u] is supported."

/-- `%c` with filter letters: Spot's `printable_scc_info`. -/
def sccCount (inp : Input) (c : Char) (arg : Option (List Char)) : Except String String := do
  let A := inp.aut
  let (comp, members) := autSccs A
  match arg with
  | none => return toString members.size
  | some a =>
    let err (s : String) : Except String Unit :=
      .error s!"unknown option '{s}' in '{escText c a}'"
    -- the filters: (keep when the predicate holds, predicate index)
    let rec letters : Nat → List Char → Except String (List (Bool × Nat))
      | 0, _ => .ok []
      | _, [] => .ok []
      | fuel + 1, ch :: rest => do
        let one (b : Bool) (k : Nat) : Except String (List (Bool × Nat)) :=
          return (b, k) :: (← letters fuel rest)
        match ch with
        | 'a' | 'R' => one true 0
        | 'A' | 'r' => one true 1
        | 'c' => one true 2
        | 'C' => one false 2
        | 't' => one true 3
        | 'T' => one false 3
        | 'v' => one true 4
        | 'V' => one false 4
        | 'w' => one true 5
        | 'W' => one false 5
        | 'i' =>
            match rest with
            | 'w' :: rest' => return (true, 6) :: (← letters fuel rest')
            | d :: _ => do err (String.ofList ['i', d]); return []
            | [] => do err "i]"; return []
        | 'I' =>
            match rest with
            | 'W' :: rest' => return (false, 6) :: (← letters fuel rest')
            | d :: _ => do err (String.ofList ['I', d]); return []
            | [] => do err "I]"; return []
        | ' ' | '\t' | '\n' | ',' => letters fuel rest
        | d => do err d.toString; return []
    let fs ← letters (a.length + 1) a
    -- the position of each state in its SCC
    let pos := members.foldl (fun p cs =>
      (List.range cs.size).foldl (fun p j => p.set! (cs.getD j 0) j) p)
      (Array.replicate A.numStates 0)
    let count := (List.range members.size).countP fun c =>
      let inC := fun q => comp.getD q none == some c
      let s := autSccInfo A inC pos (members.getD c #[])
      let weak := !s.accepting || s.markSets == 1
      let pred : Nat → Bool
        | 0 => s.accepting
        | 1 => !s.accepting
        | 2 => s.complete
        | 3 => s.accepting && s.markSets == 1 && s.complete
        | 4 => s.trivial
        | 5 => weak
        | _ => weak || !s.rejectingCycle ()
      fs.all fun (b, k) => pred k == b
    return toString count

/-- `%g`: the acceptance condition, or with brackets its name, as Spot
prints them for the condition it reads from our `Acceptance:` line
(`Front/SpotAcc.lean`). -/
def accName (inp : Input) (c : Char) (arg : Option (List Char)) : Except String String := do
  let code := SpotAcc.ofAcc inp.aut.acc
  match arg with
  | none => return SpotAcc.toText code
  | some a =>
    match SpotAcc.nameOpts a with
    | .error d => throw s!"while processing {escText c a}, unknown option for acc_cond::name(): {d}"
    | .ok o => return SpotAcc.name o inp.aut.numSets code

/-- `%h`: the automaton in HOA on one line, with Spot's `print_hoa`
options among those our printer supports. -/
def hoa (inp : Input) (c : Char) (arg : Option (List Char)) : Except String String := do
  let opts := arg.getD []
  let rec parse : Nat → List Char → Bool → Except String Bool
    | 0, _, v => .ok v
    | _, [], v => .ok v
    | fuel + 1, '1' :: '.' :: '1' :: rest, _ => parse fuel rest true
    | fuel + 1, '1' :: '.' :: '0' :: rest, _ => parse fuel rest false
    | fuel + 1, '1' :: rest, _ => parse fuel rest false
    | fuel + 1, ch :: rest, v =>
        if ch == 'l' || ch == 's' || ch == 'K' then parse fuel rest v
        else if "bikmtv".contains ch then
          .error s!"while processing {escText c opts}, the HOA option '{ch}' is not supported by this implementation"
        else .error s!"unknown option for print_hoa(): {ch}"
  let v11 ← parse (opts.length + 1) opts false
  let lines := inp.aut.hoaLines (inp.name.getD "") v11 inp.complete (oneLine := true)
    (colored := inp.colored)
  let lines := if inp.name.isNone then lines.filter (!·.startsWith "name: ") else lines
  return " ".intercalate lines

/-- `%u`: universal branching, which our automata never have. -/
def univ (c : Char) (arg : Option (List Char)) : Except String String :=
  match arg with
  | none | some [] | some ['e'] | some ['s'] => .ok "0"
  | some a@(d :: _) => .error s!"unknown option '{d}' in '{escText c a}'"

/-- `%x`: the atomic propositions, counted or listed. -/
def aps (inp : Input) (c : Char) (arg : Option (List Char)) : Except String String := do
  match arg with
  | none => return toString inp.aut.aps.length
  | some a =>
    let mut style := 's'
    let mut paren := false
    let mut sep := ""
    for ch in a do
      if ch == 'p' then paren := true
      else if "cdsn".contains ch then style := ch
      else if ch.isAlphanum then throw s!"unknown option '{ch}' in '{escText c a}'"
      else sep := sep.push ch
    let sep' := if sep.isEmpty then " " else sep
    let sorted := inp.aut.aps.mergeSort fun p q => decide (strverscmp p q ≤ 0)
    let shown := sorted.map fun p =>
      let s := match style with
        | 'n' => p
        | 'd' => "\"" ++ escapeC p ++ "\""
        | 'c' => "\"" ++ escapeCsv p ++ "\""
        | _ => LTL.toSpot (.ap p)
      if paren then "(" ++ s ++ ")" else s
    return sep'.intercalate shown

/-- Expand one escape `%c` or `%[arg]c`. -/
def escape (inp : Input) (c : Char) (arg : Option (List Char)) : Except String String :=
  let A := inp.aut
  match c with
  | '%' => .ok "%"
  | 'f' => .ok inp.formula
  | 'F' => .ok inp.file
  | 'L' => .ok (toString inp.line)
  | 'l' => .ok (toString inp.index)
  | 'm' => .ok (inp.name.getD "")
  | '<' | '>' => .ok ""
  | 'a' => .ok (toString A.numSets)
  -- the test behind the printed `deterministic` property
  | 'd' => .ok (if A.isDetB then "1" else "0")
  | 'n' => .ok (toString ((List.range A.numStates).countP (autNondetState A)))
  | 'p' => .ok (if (List.range A.numStates).all (autCompleteState A) then "1" else "0")
  | 's' => size c arg (autReachable A).length A.numStates
  | 'e' =>
      size c arg ((autReachable A).foldl (fun n q => n + (A.out q).length) 0)
        (A.edges.foldl (fun n es => n + es.length) 0)
  | 't' =>
      let count (qs : List Nat) := qs.foldl (fun n q =>
        (A.out q).foldl (fun n e => n + autLetters A e) n) 0
      size c arg (count (autReachable A)) (count (List.range A.numStates))
  | 'c' | 'S' => sccCount inp c arg
  | 'g' => accName inp c arg
  | 'h' => hoa inp c arg
  | 'u' => univ c arg
  | 'x' => aps inp c arg
  | _ =>
    match unsupportedEscape c with
    | some what => .error s!"%{c} ({what}) is not supported by this implementation"
    | none => .ok ("%" ++ (if arg.isSome then "[" else c.toString))

/-- Split at the first `]`: the bracket's content and what follows. -/
def readBracket : List Char → Option (List Char × List Char)
  | [] => none
  | ']' :: r => some ([], r)
  | c :: r => (readBracket r).map fun (a, b) => (c :: a, b)

/-- Spot's message for `%[` without `]`; `rest` starts at the `%`. -/
def unclosed (rest : List Char) : String :=
  s!"'{String.ofList rest}' has unclosed bracket"

/-- Expand a FORMAT string (Spot's `formater::format`). -/
def expand (inp : Input) : Nat → List Char → Except String String
  | 0, _ => .ok ""
  | _, [] => .ok ""
  | fuel + 1, '"' :: r =>
      match r.span (· != '"') with
      | (_, []) => return "\"" ++ (← expand inp fuel r)
      | (inner, _ :: after) =>
          return "\"" ++ escapeCsv (← expand inp fuel inner) ++ "\"" ++ (← expand inp fuel after)
  | fuel + 1, '%' :: r =>
      match r with
      | [] => .ok "%"
      | '[' :: r' =>
          match readBracket r' with
          | none => .error (unclosed ('%' :: r))
          | some (_, []) => .ok "%"
          | some (a, c :: rest) => return (← escape inp c (some a)) ++ (← expand inp fuel rest)
      | c :: rest => return (← escape inp c none) ++ (← expand inp fuel rest)
  | fuel + 1, c :: r => return c.toString ++ (← expand inp fuel r)

/-- Expand a FORMAT string for one automaton. -/
def format (fmt : String) (inp : Input) : Except String String :=
  expand inp (fmt.length + 1) fmt.toList

/-- The escape letters used in a FORMAT string, or Spot's unclosed
bracket error (Spot's `formater::scan`). -/
def scan : Nat → List Char → Except String (List Char)
  | 0, _ => .ok []
  | _, [] => .ok []
  | fuel + 1, '%' :: r =>
      match r with
      | [] => .ok []
      | '[' :: r' =>
          match readBracket r' with
          | none => .error (unclosed ('%' :: r))
          | some (_, []) => .ok []
          | some (_, c :: rest) => return c :: (← scan fuel rest)
      | c :: rest => return c :: (← scan fuel rest)
  | fuel + 1, _ :: r => scan fuel r

/-- Check a FORMAT string before any formula is read: brackets are closed
(as Spot checks) and no rejected escape is used. -/
def check (option fmt : String) : Except String Unit := do
  let cs ← scan (fmt.length + 1) fmt.toList
  for c in cs do
    if let some what := unsupportedEscape c then
      throw s!"option '{option}': %{c} ({what}) is not supported by this implementation"

end Fmt
end Ltl2tgba
