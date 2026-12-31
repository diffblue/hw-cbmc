/-
Module: Proof — the tokens of the printed HOA text

`lex_hoaText`: the HOA reader's lexer (`Hoa.lex`, `Spec/Hoa.lean`) reads
the text `Aut.hoaText` prints (`Front/Print.lean`), in one-line and in
multi-line form, as the token list `hoaToks`: the header items, `--BODY--`,
one item per state with its edges, `--END--`.  The `properties:` items
are those of `propLines`, however it breaks the line; the `acc-name:`
item is one of the names `SpotAcc.hoaName` gives, which all lex to an
identifier followed by identifiers and integers.
-/

import Ltl2tgba.Proof.HoaPrintExpr

namespace Ltl2tgba
namespace Hoa

@[simp] theorem toString_string (s : String) : toString s = s := rfl

@[simp] theorem int_repr_natCast (n : Nat) : (n : Int).repr = n.repr := rfl

theorem lex_nil : lex [] = some [] := by rw [lex.eq_def]

/-! ## Lines -/

/-- Lines whose texts lex to the given tokens, line by line. -/
def LinesTo (ls : List String) (ts : List Token) : Prop :=
  ∃ ps : List (String × List Token), ls = ps.map (·.1) ∧ ts = ps.flatMap (·.2) ∧
    ∀ p ∈ ps, LexesTo p.1.toList p.2

theorem LinesTo.nil : LinesTo [] [] := ⟨[], rfl, rfl, by simp⟩

theorem LinesTo.single {l : String} {ts : List Token} (h : LexesTo l.toList ts) :
    LinesTo [l] ts := ⟨[(l, ts)], rfl, by simp, by simpa using h⟩

theorem LinesTo.append {a b ta tb} (ha : LinesTo a ta) (hb : LinesTo b tb) :
    LinesTo (a ++ b) (ta ++ tb) := by
  obtain ⟨pa, rfl, rfl, ha⟩ := ha
  obtain ⟨pb, rfl, rfl, hb⟩ := hb
  refine ⟨pa ++ pb, by simp, by simp, ?_⟩
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact ha p h
  · exact hb p h

theorem LinesTo.cons {l ls t ts} (h : LexesTo (String.toList l) t) (hs : LinesTo ls ts) :
    LinesTo (l :: ls) (t ++ ts) := (LinesTo.single h).append hs

theorem LinesTo.flatMap {β : Type} (xs : List β) (f : β → List String) (g : β → List Token)
    (h : ∀ x ∈ xs, LinesTo (f x) (g x)) : LinesTo (xs.flatMap f) (xs.flatMap g) := by
  induction xs with
  | nil => exact LinesTo.nil
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact (h x (by simp)).append (ih fun y hy => h y (by simp [hy]))

theorem lex_join {ps : List (String × List Token)} (h : ∀ p ∈ ps, LexesTo p.1.toList p.2) :
    lex (String.join ((ps.map (·.1)).map (· ++ "\n"))).toList = some (ps.flatMap (·.2)) := by
  induction ps with
  | nil => simp [lex]
  | cons p ps ih =>
    have hp := h p (by simp)
    have := ih fun q hq => h q (by simp [hq])
    simp only [List.map_cons, String.join_cons, String.toList_append, List.flatMap_cons] at this ⊢
    rw [List.append_assoc, hp _ (by simp [Delim])]
    simp only [show "\n".toList = ['\n'] from rfl, List.singleton_append,
      lex_space (c := '\n') (by decide), this]
    rfl

theorem lex_intercalate {p : String × List Token} {ps : List (String × List Token)}
    (h : ∀ q ∈ p :: ps, LexesTo q.1.toList q.2) :
    lex (" ".intercalate ((p :: ps).map (·.1)) ++ "\n").toList =
      some ((p :: ps).flatMap (·.2)) := by
  simp only [String.toList_append, String.toList_intercalate, List.map_map]
  induction ps generalizing p with
  | nil =>
    have hp := h p (by simp)
    simp only [List.map_cons, List.map_nil, List.intercalate_singleton, Function.comp_apply,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hp _ (by simp [Delim])]
    simp only [show "\n".toList = ['\n'] from rfl, lex_space (c := '\n') (by decide)]
    rw [lex_nil]; simp
  | cons q qs ih =>
    have hp := h p (by simp)
    have := ih (p := q) fun r hr => h r (by
      simp only [List.mem_cons] at hr ⊢
      rcases hr with hr | hr
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr hr))
    simp only [List.map_cons, List.intercalate_cons_cons, Function.comp_apply,
      List.flatMap_cons] at this ⊢
    simp only [List.append_assoc]
    rw [hp _ (by simp [Delim])]
    simp only [show " ".toList = [' '] from rfl, List.singleton_append,
      lex_space (c := ' ') (by decide)]
    rw [show (" ".toList) = [' '] from rfl] at this
    rw [this]
    rfl

/-- Lines that lex line by line form a text that lexes to all their
tokens, in one-line and in multi-line form. -/
theorem lex_lines {ls : List String} {ts : List Token} (h : LinesTo ls ts) (hne : ls ≠ []) :
    lex (String.join (ls.map (· ++ "\n"))).toList = some ts ∧
      lex (" ".intercalate ls ++ "\n").toList = some ts := by
  obtain ⟨ps, rfl, rfl, h⟩ := h
  refine ⟨lex_join h, ?_⟩
  cases ps with
  | nil => simp at hne
  | cons p ps => exact lex_intercalate h

/-! ## Pieces of lines -/

theorem LexesTo.append_opt {a ta b tb} (ha : LexesTo a ta) (hb : LexesTo b tb)
    (hd : (b = [] ∧ tb = []) ∨ StartsDelim b) : LexesTo (a ++ b) (ta ++ tb) := by
  rcases hd with ⟨rfl, rfl⟩ | hd
  · simpa using ha
  · exact ha.append hb hd

/-- The tokens of a set of marks. -/
def marksToks (ms : List Nat) : List Token :=
  if ms.isEmpty then [] else .lbrace :: ms.map .int ++ [.rbrace]

theorem lexesTo_nats (m : Nat) (ms : List Nat) :
    LexesTo (" ".intercalate ((m :: ms).map toString)).toList ((m :: ms).map .int) := by
  induction ms generalizing m with
  | nil => simpa using lexesTo_nat m
  | cons m' ms ih =>
    have h := (lexesTo_nat m).append (lexesAny_space.append (ih m'))
      (startsDelim_cons (by simp [Delim]))
    refine h.congr ?_ (by simp)
    simp [String.intercalate_cons_cons]

theorem lexes_marksStr (ms : List Nat) :
    ((marksStr ms).toList = [] ∧ marksToks ms = []) ∨
      (StartsDelim (marksStr ms).toList ∧ LexesAny (marksStr ms).toList (marksToks ms)) := by
  cases ms with
  | nil => left; simp [marksStr, marksToks]
  | cons m ms =>
    right
    have h := (lexesAny_space.append_any lexesAny_char_lbrace).append
      (((lexesTo_nats m ms).append_any lexesAny_char_rbrace (startsDelim_cons (by simp [Delim]))).to)
    refine ⟨?_, ?_⟩
    · intro r; simp [marksStr, Delim]
    · intro r
      have := (((lexesTo_nats m ms).append_any lexesAny_char_rbrace
        (startsDelim_cons (by simp [Delim]))))
      have h2 := (lexesAny_space.append_any lexesAny_char_lbrace).append_any this
      refine (h2.congr ?_ ?_) r
      · simp [marksStr]
      · simp [marksToks]

theorem lexesTo_marks_after {a ta} (ha : LexesTo a ta) (ms : List Nat) :
    LexesTo (a ++ (marksStr ms).toList) (ta ++ marksToks ms) := by
  rcases lexes_marksStr ms with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; simpa using ha
  · exact ha.append h2.to h1

/-- A header name given as a literal, its colon and a space. -/
theorem lexesAny_head (s : String) (hs : IsWord s.toList) :
    LexesAny (s.toList ++ [':', ' ']) [.header s] := by
  have h := (lexesAny_header hs).append_any lexesAny_space
  refine h.congr (by simp) (by simp [String.ofList_toList])

theorem lexesTo_ident (s : String) (hs : IsWord s.toList) (hw : word s.toList = .ident s) :
    LexesTo s.toList [.ident s] := (lexesTo_word hs).congr rfl (by rw [hw])

/-! ## Header lines -/

theorem lexes_version (v11 : Bool) :
    LexesTo (if v11 then "HOA: v1.1" else "HOA: v1").toList
      [.header "HOA", .ident (if v11 then "v1.1" else "v1")] := by
  cases v11
  · have := (lexesAny_head "HOA" (by decide)).append (lexesTo_ident "v1" (by decide) (by decide))
    exact this.congr (by simp) rfl
  · have := (lexesAny_head "HOA" (by decide)).append
      (lexesTo_ident "v1.1" (by decide) (by decide))
    exact this.congr (by simp) rfl

theorem lexes_name (name : String) :
    LexesTo ("name: \"" ++ escapeQuoted name ++ "\"").toList [.header "name", .str name] := by
  have := (lexesAny_head "name" (by decide)).append_any (lexesAny_quoted name)
  exact this.to.congr (by simp) rfl

theorem lexes_intItem (s : String) (hs : IsWord s.toList) (n : Nat) :
    LexesTo (s ++ ": " ++ toString n).toList [.header s, .int n] := by
  have := (lexesAny_head s hs).append (lexesTo_nat n)
  exact this.congr (by simp) rfl

theorem lexesAny_aps (aps : List String) :
    LexesAny (String.join (aps.map fun p => " \"" ++ escapeQuoted p ++ "\"")).toList
      (aps.map .str) := by
  induction aps with
  | nil => simpa using lexesAny_nil
  | cons p ps ih =>
    have := (lexesAny_space.append_any (lexesAny_quoted p)).append_any ih
    exact this.congr (by simp) (by simp)

theorem lexes_ap (aps : List String) :
    LexesTo (s!"AP: {aps.length}" ++ String.join (aps.map fun p => " \"" ++ escapeQuoted p ++ "\"")).toList
      (.header "AP" :: .int aps.length :: aps.map .str) := by
  have h1 := lexes_intItem "AP" (by decide) aps.length
  have := h1.append_opt (lexesAny_aps aps).to (by
    cases aps with
    | nil => left; simp
    | cons p ps => right; intro r; simp [Delim])
  exact this.congr (by simp) (by simp)

theorem lexes_acceptance (k : Nat) (c : AccCond) :
    LexesTo (s!"Acceptance: {k} " ++ c.toHoa).toList
      (.header "Acceptance" :: .int k :: c.tree.toks) := by
  have h1 := lexes_intItem "Acceptance" (by decide) k
  have := h1.append (lexesAny_space.append c.lexesTo_toHoa) (startsDelim_cons (by simp [Delim]))
  exact this.congr (by simp) (by simp)

/-! ## Names of acceptance conditions -/

/-- `w` followed by a space and more. -/
theorem lexes_word_sp (w : String) (hw : IsWord w.toList) (hi : word w.toList = .ident w)
    {r : List Char} {ts : List Token} (h : LexesTo r ts) :
    LexesTo (w.toList ++ ' ' :: r) (.ident w :: ts) := by
  have := (lexesTo_ident w hw hi).append (lexesAny_space.append h)
    (startsDelim_cons (by simp [Delim]))
  exact this.congr (by simp) (by simp)

theorem lexes_sp_nats (ps : List Nat) :
    LexesTo (String.join (ps.map fun p => s!" {p}")).toList (ps.map .int) ∧
      ((ps = [] ∧ (String.join (ps.map fun p => s!" {p}")).toList = []) ∨
        StartsDelim (String.join (ps.map fun p => s!" {p}")).toList) := by
  induction ps with
  | nil => exact ⟨by simpa using lexesTo_nil, Or.inl ⟨rfl, by simp⟩⟩
  | cons p ps ih =>
    refine ⟨?_, Or.inr (fun r => by simp [Delim])⟩
    have := lexesAny_space.append ((lexesTo_nat p).append_opt ih.1 (by
      rcases ih.2 with ⟨h1, h2⟩ | h
      · left; exact ⟨h2, by simp [h1]⟩
      · right; exact h))
    exact this.congr (by simp) (by simp)

/-- The arguments of an `acc-name:` item. -/
def NameToks (ts : List Token) : Prop := accNameOk ts = true

theorem hoaName_lexes (k : Nat) (c : SpotAcc.Code) (nm : String)
    (h : SpotAcc.hoaName k c = some nm) : ∃ ts, LexesTo nm.toList ts ∧ NameToks ts := by
  unfold SpotAcc.hoaName at h
  split at h
  · cases h
    split
    · exact ⟨_, lexesTo_ident "all" (by decide) (by decide), rfl⟩
    · split
      · exact ⟨_, lexesTo_ident "Buchi" (by decide) (by decide), rfl⟩
      · exact ⟨_, (lexes_word_sp "generalized-Buchi" (by decide) (by decide)
          (lexesTo_nat k)).congr (by simp) rfl, by simp [NameToks, accNameOk]⟩
  split at h
  · cases h
    split
    · exact ⟨_, lexesTo_ident "none" (by decide) (by decide), rfl⟩
    · split
      · exact ⟨_, lexesTo_ident "co-Buchi" (by decide) (by decide), rfl⟩
      · exact ⟨_, (lexes_word_sp "generalized-co-Buchi" (by decide) (by decide)
          (lexesTo_nat k)).congr (by simp) rfl, by simp [NameToks, accNameOk]⟩
  dsimp only at h
  by_cases hr : SpotAcc.isRabin k c > 0
  · simp only [hr, ↓reduceIte] at h
    cases h
    obtain ⟨n, hn⟩ : ∃ n : Nat, SpotAcc.isRabin k c = n := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
    rw [hn]
    exact ⟨_, (lexes_word_sp "Rabin" (by decide) (by decide) (lexesTo_nat n)).congr
      (by simp) rfl, by simp [NameToks, accNameOk]⟩
  simp only [hr, ↓reduceIte] at h
  by_cases hs : SpotAcc.isStreett k c > 0
  · simp only [hs, ↓reduceIte] at h
    cases h
    obtain ⟨n, hn⟩ : ∃ n : Nat, SpotAcc.isStreett k c = n :=
      ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
    rw [hn]
    exact ⟨_, (lexes_word_sp "Streett" (by decide) (by decide) (lexesTo_nat n)).congr
      (by simp) rfl, by simp [NameToks, accNameOk]⟩
  simp only [hs, ↓reduceIte] at h
  split at h
  · cases h
    rename_i ps _
    have h2 := lexes_sp_nats ps
    have := lexes_word_sp "generalized-Rabin" (by decide) (by decide)
      ((lexesTo_nat ps.length).append_opt h2.1 (by
        rcases h2.2 with ⟨_, h3⟩ | h3
        · left; refine ⟨h3, ?_⟩; simp_all
        · right; exact h3))
    refine ⟨_, this.congr (by simp) rfl, ?_⟩
    simp [NameToks, accNameOk]
  split at h
  · cases h
    rename_i mx odd _
    have hk := lexesTo_nat k
    have hodd : ∀ {r ts}, LexesTo r ts → ∃ w, IsWord w.toList ∧ word w.toList = .ident w ∧
        LexesTo ((if odd then "odd " else "even ").toList ++ r) (.ident w :: ts) := by
      intro r ts hr
      cases odd
      · exact ⟨"even", by decide, by decide, (lexes_word_sp "even" (by decide) (by decide) hr).congr
          (by simp) rfl⟩
      · exact ⟨"odd", by decide, by decide, (lexes_word_sp "odd" (by decide) (by decide) hr).congr
          (by simp) rfl⟩
    obtain ⟨w1, -, -, h1⟩ := hodd hk
    have hmx : ∃ w, LexesTo ((if mx then "max " else "min ").toList ++
        ((if odd then "odd " else "even ").toList ++ (toString k).toList))
        (.ident w :: .ident w1 :: [.int k]) := by
      cases mx
      · exact ⟨"min", (lexes_word_sp "min" (by decide) (by decide) h1).congr (by simp) rfl⟩
      · exact ⟨"max", (lexes_word_sp "max" (by decide) (by decide) h1).congr (by simp) rfl⟩
    obtain ⟨w2, h2⟩ := hmx
    refine ⟨_, (lexes_word_sp "parity" (by decide) (by decide) h2).congr (by simp) rfl, ?_⟩
    simp [NameToks, accNameOk]
  · cases h

/-! ## Properties -/

/-- The words of an entry of the property list of `hoaLines`. -/
def propWords (p : String) : List String :=
  if p = "trans-labels explicit-labels" then ["trans-labels", "explicit-labels"] else [p]

/-- The entries of the property list of `hoaLines`. -/
def printedProps (A : Aut) (complete colored : Bool) : List String :=
  ["trans-labels explicit-labels", if A.stateBased then "state-acc" else "trans-acc"] ++
    (if colored then ["colored"] else []) ++
    (if complete then ["complete"] else []) ++
    (if A.isDetB then ["deterministic"] else [])

/-- The entries the printer may list. -/
def propNames : List String :=
  ["trans-labels explicit-labels", "state-acc", "trans-acc", "colored", "complete",
    "deterministic"]

theorem printedProps_mem {A : Aut} {complete colored : Bool} {p : String}
    (h : p ∈ printedProps A complete colored) : p ∈ propNames := by
  have : (printedProps A complete colored).all (fun p => propNames.contains p) = true := by
    unfold printedProps
    generalize A.stateBased = a
    generalize A.isDetB = d
    cases a <;> cases d <;> cases complete <;> cases colored <;> simp [propNames]
  simpa using List.all_eq_true.mp this p h

theorem lexes_prop {p : String} (h : p ∈ propNames) :
    LexesTo (' ' :: p.toList) ((propWords p).map .ident) := by
  simp only [propNames, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · have := lexesAny_space.append ((lexesTo_ident "trans-labels" (by decide) (by decide)).append
      (lexesAny_space.append (lexesTo_ident "explicit-labels" (by decide) (by decide)))
      (startsDelim_cons (by simp [Delim])))
    exact this.congr (by simp) (by simp [propWords])
  · exact (lexesAny_space.append (lexesTo_ident "state-acc" (by decide) (by decide))).congr (by simp)
      (by simp [propWords])
  · exact (lexesAny_space.append (lexesTo_ident "trans-acc" (by decide) (by decide))).congr (by simp)
      (by simp [propWords])
  · exact (lexesAny_space.append (lexesTo_ident "colored" (by decide) (by decide))).congr (by simp)
      (by simp [propWords])
  · exact (lexesAny_space.append (lexesTo_ident "complete" (by decide) (by decide))).congr (by simp)
      (by simp [propWords])
  · exact (lexesAny_space.append (lexesTo_ident "deterministic" (by decide) (by decide))).congr (by simp)
      (by simp [propWords])

/-- A `properties:` line, as characters. -/
def propLine (c : List String) : List Char :=
  "properties:".toList ++ c.flatMap fun p => ' ' :: p.toList

theorem propLines_spec (oneLine : Bool) (ps : List String) :
    ∃ chunks : List (List String), (Aut.propLines oneLine ps).map String.toList =
      chunks.map propLine ∧ chunks.flatten = ps := by
  let step (acc : List String × String × Nat) (p : String) :=
    let (done, cur, left) := acc
    let l := p.length + 1
    if !oneLine && left < l then (done ++ [cur], "properties: " ++ p, 60 - l)
    else (done, cur ++ " " ++ p, left - l)
  have hdef : Aut.propLines oneLine ps =
      (let (done, cur, _) := ps.foldl step ([], "properties:", 60); done ++ [cur]) := rfl
  -- the invariant of the fold
  have inv : ∀ (qs : List String) (acc : List String × String × Nat) (pre : List String),
      (∃ chunks c, acc.1.map String.toList = chunks.map propLine ∧ acc.2.1.toList = propLine c ∧
        (chunks ++ [c]).flatten = pre) →
      ∃ chunks c, (qs.foldl step acc).1.map String.toList = chunks.map propLine ∧
        (qs.foldl step acc).2.1.toList = propLine c ∧ (chunks ++ [c]).flatten = pre ++ qs := by
    intro qs
    induction qs with
    | nil => intro acc pre h; simpa using h
    | cons p qs ih =>
      intro acc pre ⟨chunks, c, h1, h2, h3⟩
      obtain ⟨done, cur, left⟩ := acc
      rw [List.foldl_cons, show pre ++ p :: qs = (pre ++ [p]) ++ qs by simp]
      apply ih
      simp only [step]
      split
      · refine ⟨chunks ++ [c], [p], ?_, ?_, ?_⟩
        · simp only [List.map_append, List.map_cons, List.map_nil] at h1 ⊢
          rw [h1, ← h2]
        · simp [propLine]
        · simp [← h3]
      · refine ⟨chunks, c ++ [p], h1, ?_, ?_⟩
        · simp only at h2; simp [h2, propLine]
        · simp [← h3]
  obtain ⟨chunks, c, h1, h2, h3⟩ := inv ps ([], "properties:", 60) []
    ⟨[], [], rfl, by simp [propLine], rfl⟩
  refine ⟨chunks ++ [c], ?_, by simpa using h3⟩
  rw [hdef]
  simp only [List.map_append, List.map_cons, List.map_nil] at h1 ⊢
  rw [h1, h2]

theorem linesTo_of_map {X : Type} (f : X → List Char) (g : X → List Token) :
    ∀ (ls : List String) (cs : List X), (∀ x ∈ cs, LexesTo (f x) (g x)) →
      ls.map String.toList = cs.map f → LinesTo ls (cs.flatMap g)
  | [], [], _, _ => LinesTo.nil
  | l :: ls, c :: cs, hx, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have := LinesTo.cons (l := l) (h.1 ▸ hx c (by simp))
      (linesTo_of_map f g ls cs (fun x hx' => hx x (by simp [hx'])) h.2)
    simpa using this
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

theorem LinesTo.congr {ls ls' ts ts'} (h : LinesTo ls ts) (h1 : ls = ls') (h2 : ts = ts') :
    LinesTo ls' ts' := h1 ▸ h2 ▸ h

theorem lexes_propLine (c : List String) (hc : ∀ p ∈ c, p ∈ propNames) :
    LexesTo (propLine c) (.header "properties" :: c.flatMap fun p => (propWords p).map .ident) := by
  have hj : LexesTo (c.flatMap fun p => ' ' :: p.toList) (c.flatMap fun p => (propWords p).map .ident) ∧
      ((c = [] ∧ (c.flatMap fun p => ' ' :: p.toList) = []) ∨
        StartsDelim (c.flatMap fun p => ' ' :: p.toList)) := by
    induction c with
    | nil => exact ⟨by simpa using lexesTo_nil, Or.inl ⟨rfl, rfl⟩⟩
    | cons p c ih =>
      have ih := ih fun q hq => hc q (by simp [hq])
      refine ⟨?_, Or.inr fun r => by simp [Delim]⟩
      have := (lexes_prop (hc p (by simp))).append_opt ih.1 (by
        rcases ih.2 with ⟨h1, h2⟩ | h
        · left; exact ⟨h2, by simp [h1]⟩
        · right; exact h)
      simpa using this
  have hh := (lexesAny_header (w := "properties".toList) (by decide))
  rcases hj.2 with ⟨rfl, _⟩ | hd
  · simpa [propLine] using hh.to
  · exact (hh.append hj.1).congr (by simp [propLine]) (by simp)

/-! ## The whole text -/

/-- The tokens of an edge line. -/
def edgeToks (e : Edge) : List Token :=
  .lbrack :: e.label.tree.toks ++ .rbrack :: .int e.dst :: marksToks e.marks

/-- The arguments of the `State:` item of state `q`. -/
def stateArgs (A : Aut) (q : Nat) : List Token :=
  .int q :: marksToks (A.marksOf q) ++ (A.out q).flatMap edgeToks

/-- The tokens of the body. -/
def bodyToks (A : Aut) : List Token :=
  (List.range A.numStates).flatMap fun q => .header "State" :: stateArgs A q

/-- The header items, given the `acc-name:` item (if any) and the
properties of each `properties:` line. -/
def hdrItems (A : Aut) (name : String) (v11 : Bool) (accItems : List (String × List Token))
    (chunks : List (List String)) : List (String × List Token) :=
  [("HOA", [.ident (if v11 then "v1.1" else "v1")]), ("name", [.str name]),
    ("States", [.int A.numStates]), ("Start", [.int A.start]),
    ("AP", .int A.aps.length :: A.aps.map .str)] ++ accItems ++
  [("Acceptance", .int A.numSets :: A.acc.tree.toks)] ++
  chunks.map fun c => ("properties", c.flatMap fun p => (propWords p).map .ident)

/-- The tokens of header items. -/
def itemToks (its : List (String × List Token)) : List Token :=
  its.flatMap fun it => .header it.1 :: it.2

theorem lexes_edge (e : Edge) :
    LexesTo ("[" ++ e.label.toHoa ++ "] " ++ toString e.dst ++ marksStr e.marks).toList
      (edgeToks e) := by
  have h1 := lexesTo_marks_after (lexesTo_nat e.dst) e.marks
  have h2 := (lexesAny_char_rbrack.append_any lexesAny_space).append h1
  have h3 := e.label.lexesTo_toHoa.append h2 (startsDelim_cons (by simp [Delim]))
  have h4 := lexesAny_char_lbrack.append h3
  exact h4.congr (by simp) (by simp [edgeToks])

theorem lexes_state (A : Aut) (q : Nat) :
    LinesTo ((s!"State: {q}" ++ marksStr (A.marksOf q)) ::
      (A.out q).map fun e => "[" ++ e.label.toHoa ++ "] " ++ toString e.dst ++ marksStr e.marks)
      (.header "State" :: stateArgs A q) := by
  have h1 := lexesTo_marks_after (lexes_intItem "State" (by decide) q) (A.marksOf q)
  have h2 : LinesTo ((A.out q).map fun e => "[" ++ e.label.toHoa ++ "] " ++ toString e.dst ++
      marksStr e.marks) ((A.out q).flatMap edgeToks) := by
    rw [List.map_eq_flatMap]
    exact LinesTo.flatMap _ _ _ fun e _ => LinesTo.single (lexes_edge e)
  have := LinesTo.cons (h1.congr (cs' := (s!"State: {q}" ++ marksStr (A.marksOf q)).toList)
    (by simp) rfl) h2
  simpa [stateArgs] using this

theorem lines_hoaLines (A : Aut) (name : String) (v11 complete oneLine colored : Bool) :
    ∃ accItems chunks,
      (accItems = [] ∨ ∃ nts, accItems = [("acc-name", nts)] ∧ NameToks nts) ∧
      chunks.flatten = printedProps A complete colored ∧
      LinesTo (A.hoaLines name v11 complete oneLine colored)
        (itemToks (hdrItems A name v11 accItems chunks) ++ .body :: bodyToks A ++ [.end]) := by
  obtain ⟨chunks, hch1, hch2⟩ := propLines_spec oneLine (printedProps A complete colored)
  have hprops : LinesTo (Aut.propLines oneLine (printedProps A complete colored))
      (chunks.flatMap fun c => .header "properties" :: c.flatMap fun p => (propWords p).map .ident) :=
    linesTo_of_map propLine _ _ chunks (fun c hc => lexes_propLine c fun p hp =>
      printedProps_mem (A := A) (complete := complete) (colored := colored)
        (by rw [← hch2]; exact List.mem_flatten.mpr ⟨c, hc, hp⟩)) hch1
  have hbody : LinesTo ((List.range A.numStates).flatMap fun q =>
      (s!"State: {q}" ++ marksStr (A.marksOf q)) ::
        (A.out q).map fun e => "[" ++ e.label.toHoa ++ "] " ++ toString e.dst ++ marksStr e.marks)
      (bodyToks A) :=
    LinesTo.flatMap _ _ _ fun q _ => lexes_state A q
  have hfront : LinesTo
      [if v11 then "HOA: v1.1" else "HOA: v1", "name: \"" ++ escapeQuoted name ++ "\"",
        s!"States: {A.numStates}", s!"Start: {A.start}",
        s!"AP: {A.aps.length}" ++ String.join (A.aps.map fun p => " \"" ++ escapeQuoted p ++ "\"")]
      ([.header "HOA", .ident (if v11 then "v1.1" else "v1")] ++ [.header "name", .str name] ++
        [.header "States", .int A.numStates] ++ [.header "Start", .int A.start] ++
        (.header "AP" :: .int A.aps.length :: A.aps.map .str)) := by
    have := LinesTo.cons (lexes_version v11) <| LinesTo.cons (lexes_name name) <|
      LinesTo.cons ((lexes_intItem "States" (by decide) A.numStates).congr
        (cs' := (s!"States: {A.numStates}").toList) (by simp) rfl) <|
      LinesTo.cons ((lexes_intItem "Start" (by decide) A.start).congr
        (cs' := (s!"Start: {A.start}").toList) (by simp) rfl) <|
      LinesTo.single (lexes_ap A.aps)
    exact this.congr rfl (by simp)
  have hacc : LinesTo [s!"Acceptance: {A.numSets} " ++ A.acc.toHoa]
      (.header "Acceptance" :: .int A.numSets :: A.acc.tree.toks) :=
    LinesTo.single (lexes_acceptance A.numSets A.acc)
  have hend : LinesTo ["--BODY--"] [.body] := LinesTo.single lexesAny_bodyTok.to
  have hend' : LinesTo ["--END--"] [.end] := LinesTo.single lexesAny_endTok.to
  cases hn : A.acc.accName A.numSets with
  | none =>
    refine ⟨[], chunks, Or.inl rfl, hch2, ?_⟩
    have := ((((hfront.append LinesTo.nil).append hacc).append hprops).append hend).append
      (hbody.append hend')
    refine this.congr ?_ ?_
    · simp only [Aut.hoaLines, hn]; simp [printedProps]
    · simp [itemToks, hdrItems, List.flatMap_map]
  | some nm =>
    obtain ⟨nts, h1, h2⟩ := hoaName_lexes A.numSets (SpotAcc.ofAcc A.acc) nm hn
    refine ⟨[("acc-name", nts)], chunks, Or.inr ⟨nts, rfl, h2⟩, hch2, ?_⟩
    have hname : LinesTo ["acc-name: " ++ nm] (.header "acc-name" :: nts) :=
      LinesTo.single (((lexesAny_head "acc-name" (by decide)).append h1).congr (by simp) rfl)
    have := ((((hfront.append hname).append hacc).append hprops).append hend).append
      (hbody.append hend')
    refine this.congr ?_ ?_
    · simp only [Aut.hoaLines, hn]; simp [printedProps]
    · simp [itemToks, hdrItems, List.flatMap_map]

/-- The text the executable prints lexes to the tokens of the header
items, `--BODY--`, the states and `--END--`. -/
theorem lex_hoaText (A : Aut) (name : String) (v11 complete oneLine colored : Bool) :
    ∃ accItems chunks,
      (accItems = [] ∨ ∃ nts, accItems = [("acc-name", nts)] ∧ NameToks nts) ∧
      chunks.flatten = printedProps A complete colored ∧
      lex (A.hoaText name v11 complete oneLine colored).toList =
        some (itemToks (hdrItems A name v11 accItems chunks) ++ .body :: bodyToks A ++ [.end]) := by
  obtain ⟨accItems, chunks, h1, h2, h3⟩ := lines_hoaLines A name v11 complete oneLine colored
  refine ⟨accItems, chunks, h1, h2, ?_⟩
  have hne : A.hoaLines name v11 complete oneLine colored ≠ [] := by simp [Aut.hoaLines]
  have := lex_lines h3 hne
  unfold Aut.hoaText
  cases oneLine
  · simpa using this.1
  · simpa using this.2

end Hoa
end Ltl2tgba
