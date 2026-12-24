/-
Module: Proof — the HOA reader's lexer on printed text

Lemmas that say which tokens `Hoa.lex` (`Spec/Hoa.lean`) reads from the
pieces our printer writes: numbers, words, header names, quoted strings
(`escapeQuoted`), punctuation, and their concatenations.

* `LexesTo cs ts`: whatever follows, as long as it starts with a
  delimiter (`Delim`: white space or punctuation), `cs` lexes to `ts`.
* `LexesAny cs ts`: the same whatever follows (punctuation, strings,
  header names, white space).
-/

import Ltl2tgba.Spec.Hoa
import Ltl2tgba.Front.Print

namespace Ltl2tgba
namespace Hoa

/-- Text that starts with a character ending any token, or is empty. -/
def Delim : List Char → Prop
  | [] => True
  | c :: _ => c = ' ' ∨ c = '\n' ∨ c = '(' ∨ c = ')' ∨ c = '[' ∨ c = ']' ∨
      c = '{' ∨ c = '}' ∨ c = '&' ∨ c = '|'

/-- `cs` lexes to `ts` when followed by a delimiter. -/
def LexesTo (cs : List Char) (ts : List Token) : Prop :=
  ∀ rest, Delim rest → lex (cs ++ rest) = (ts ++ ·) <$> lex rest

/-- `cs` lexes to `ts` whatever follows. -/
def LexesAny (cs : List Char) (ts : List Token) : Prop :=
  ∀ rest, lex (cs ++ rest) = (ts ++ ·) <$> lex rest

/-- A nonempty text whose first character is a delimiter. -/
def StartsDelim (cs : List Char) : Prop := ∀ rest, Delim (cs ++ rest)

theorem LexesAny.to {cs ts} (h : LexesAny cs ts) : LexesTo cs ts := fun r _ => h r

theorem map_append_comp (a b : List Token) (o : Option (List Token)) :
    (a ++ ·) <$> ((b ++ ·) <$> o) = ((a ++ b) ++ ·) <$> o := by
  cases o <;> simp

theorem LexesTo.append {a ta b tb} (ha : LexesTo a ta) (hb : LexesTo b tb)
    (hd : StartsDelim b) : LexesTo (a ++ b) (ta ++ tb) := by
  intro r hr
  rw [List.append_assoc, ha _ (hd r), hb r hr, map_append_comp]

theorem LexesAny.append {a ta b tb} (ha : LexesAny a ta) (hb : LexesTo b tb) :
    LexesTo (a ++ b) (ta ++ tb) := by
  intro r hr
  rw [List.append_assoc, ha _, hb r hr, map_append_comp]

theorem LexesAny.append_any {a ta b tb} (ha : LexesAny a ta) (hb : LexesAny b tb) :
    LexesAny (a ++ b) (ta ++ tb) := by
  intro r
  rw [List.append_assoc, ha _, hb r, map_append_comp]

theorem LexesTo.append_any {a ta b tb} (ha : LexesTo a ta) (hb : LexesAny b tb)
    (hd : StartsDelim b) : LexesAny (a ++ b) (ta ++ tb) := by
  intro r
  rw [List.append_assoc, ha _ (hd r), hb r, map_append_comp]

theorem map_nil_append (o : Option (List Token)) : (([] : List Token) ++ ·) <$> o = o := by
  cases o <;> rfl

theorem lexesTo_nil : LexesTo [] [] := fun r _ => by rw [map_nil_append]; rfl

theorem lexesAny_nil : LexesAny [] [] := fun r => by rw [map_nil_append]; rfl

theorem LexesTo.congr {cs cs' ts ts'} (h : LexesTo cs ts) (h1 : cs = cs') (h2 : ts = ts') :
    LexesTo cs' ts' := h1 ▸ h2 ▸ h

theorem LexesAny.congr {cs cs' ts ts'} (h : LexesAny cs ts) (h1 : cs = cs') (h2 : ts = ts') :
    LexesAny cs' ts' := h1 ▸ h2 ▸ h

theorem startsDelim_cons {c cs} (h : Delim [c]) : StartsDelim (c :: cs) := by
  intro r; simpa [Delim] using h

theorem startsDelim_append {a b} (h : StartsDelim a) : StartsDelim (a ++ b) := by
  intro r; rw [List.append_assoc]; exact h _

/-! ## Characters -/

theorem not_space_of_digit {c : Char} (h : c.isDigit = true) : isSpace c = false := by
  unfold isSpace
  revert h; unfold Char.isDigit
  cases hc : c == ' ' <;> cases hc2 : c == '\t' <;> cases hc3 : c == '\n' <;>
    cases hc4 : c == '\r' <;> simp_all <;> decide

theorem not_space_of_idStart {c : Char} (h : isIdStart c = true) : isSpace c = false := by
  unfold isSpace
  cases hc : c == ' ' <;> cases hc2 : c == '\t' <;> cases hc3 : c == '\n' <;>
    cases hc4 : c == '\r' <;> simp_all <;> revert h <;> decide

theorem not_digit_of_idStart {c : Char} (h : isIdStart c = true) : c.isDigit = false := by
  simp [isIdStart, Char.isAlpha, Char.isUpper, Char.isLower, Char.isDigit,
    UInt32.le_iff_toNat_le] at h ⊢
  rcases h with h | rfl
  · omega
  · decide

theorem delim_head {rest : List Char} (h : Delim rest) :
    ∀ c ∈ rest.head?, isIdChar c = false ∧ c.isDigit = false ∧ c ≠ ':' := by
  cases rest with
  | nil => simp
  | cons c r =>
    simp only [Delim] at h
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']
    rcases h with h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide

theorem takeWhile_app {p : Char → Bool} {xs ys : List Char} (hx : ∀ x ∈ xs, p x = true)
    (hy : ∀ y ∈ ys.head?, p y = false) : (xs ++ ys).takeWhile p = xs := by
  induction xs with
  | nil =>
    cases ys with
    | nil => simp
    | cons y ys => simp at hy; simp [hy]
  | cons x xs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hx
    simp [hx.1, ih hx.2]

theorem dropWhile_app {p : Char → Bool} {xs ys : List Char} (hx : ∀ x ∈ xs, p x = true)
    (hy : ∀ y ∈ ys.head?, p y = false) : (xs ++ ys).dropWhile p = ys := by
  induction xs with
  | nil =>
    cases ys with
    | nil => simp
    | cons y ys => simp at hy; simp [hy]
  | cons x xs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hx
    simp [hx.1, ih hx.2]

/-! ## Single tokens -/

theorem lex_space {c : Char} (h : isSpace c = true) (r : List Char) : lex (c :: r) = lex r := by
  rw [lex.eq_def]; simp [h]

theorem lexesAny_space : LexesAny [' '] [] := fun r => by
  rw [List.singleton_append, lex_space (by decide)]; generalize lex r = o; cases o <;> rfl

theorem lexesAny_newline : LexesAny ['\n'] [] := fun r => by
  rw [List.singleton_append, lex_space (by decide)]; generalize lex r = o; cases o <;> rfl

/-- Numbers, as `toString` prints them. -/
theorem lexesTo_nat (n : Nat) : LexesTo (toString n).toList [.int n] := by
  intro r hr
  have hd : ∀ c ∈ Nat.toDigits 10 n, c.isDigit = true := fun c h =>
    Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  have hr' : ∀ y ∈ r.head?, y.isDigit = false := fun y hy => (delim_head hr y hy).2.1
  simp only [Nat.toString_eq_repr, Nat.toList_repr]
  obtain ⟨c, cs, hcs⟩ : ∃ c cs, Nat.toDigits 10 n = c :: cs := by
    cases h : Nat.toDigits 10 n with
    | nil => exact absurd h Nat.toDigits_ne_nil
    | cons c cs => exact ⟨c, cs, rfl⟩
  have hc : c.isDigit = true := hd c (by simp [hcs])
  have hcs' : ∀ x ∈ cs, x.isDigit = true := fun x hx => hd x (by simp [hcs, hx])
  rw [hcs, List.cons_append, lex]
  simp only [not_space_of_digit hc, hc, ite_true, Bool.false_eq_true, ite_false,
    takeWhile_app hcs' hr', dropWhile_app hcs' hr']
  rw [← hcs, Nat.ofDigitChars_ten_toDigits]
  generalize lex r = o; cases o <;> rfl

/-- A word: an identifier start followed by identifier characters. -/
def IsWord : List Char → Prop
  | [] => False
  | c :: w => isIdStart c = true ∧ ∀ d ∈ w, isIdChar d = true

instance : DecidablePred IsWord := fun w => by
  cases w <;> unfold IsWord <;> infer_instance

theorem lexesTo_word {w : List Char} (h : IsWord w) : LexesTo w [word w] := by
  intro r hr
  cases w with
  | nil => exact h.elim
  | cons c w =>
    obtain ⟨h1, h2⟩ := h
    have hr' : ∀ y ∈ r.head?, isIdChar y = false := fun y hy => (delim_head hr y hy).1
    rw [List.cons_append, lex]
    simp only [not_space_of_idStart h1, not_digit_of_idStart h1, h1, Bool.false_eq_true,
      ite_false, ite_true]
    split
    · rename_i r' heq
      rw [dropWhile_app h2 hr'] at heq
      subst heq
      exact absurd rfl (delim_head hr ':' (by simp)).2.2
    · rw [dropWhile_app h2 hr', takeWhile_app h2 hr']
      generalize lex r = o; cases o <;> rfl

/-- A header name and its colon. -/
theorem lexesAny_header {w : List Char} (h : IsWord w) :
    LexesAny (w ++ [':']) [.header (String.ofList w)] := by
  intro r
  cases w with
  | nil => exact h.elim
  | cons c w =>
    obtain ⟨h1, h2⟩ := h
    have hcol : ∀ y ∈ (':' :: r).head?, isIdChar y = false := by simp; decide
    simp only [List.cons_append, List.append_assoc, List.nil_append]
    rw [lex.eq_def]
    simp only [not_space_of_idStart h1, not_digit_of_idStart h1, h1, Bool.false_eq_true,
      ite_false, ite_true]
    split
    · rename_i r' heq
      rw [dropWhile_app h2 hcol] at heq
      cases heq
      rw [takeWhile_app h2 hcol]
    · rename_i hne
      rw [dropWhile_app h2 hcol] at hne
      exact absurd rfl (hne r)

/-- A word given as a string literal. -/
theorem lexesTo_lit (s : String) (h : IsWord s.toList) : LexesTo s.toList [word s.toList] :=
  lexesTo_word h

theorem lexesAny_punct {c : Char} {t : Token} (r : List Char)
    (h : (if c = '(' then some Token.lparen else if c = ')' then some .rparen
      else if c = '[' then some .lbrack else if c = ']' then some .rbrack
      else if c = '{' then some .lbrace else if c = '}' then some .rbrace
      else if c = '!' then some .not else if c = '&' then some .and
      else if c = '|' then some .or else none) = some t)
    (h1 : isSpace c = false) (h2 : c.isDigit = false) (h3 : isIdStart c = false)
    (h4 : c ≠ '"') (h5 : c ≠ '/') (h6 : c ≠ '-') :
    lex (c :: r) = (t :: ·) <$> lex r := by
  rw [lex.eq_def]
  simp only [h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ite_false, false_and]
  rw [h]

theorem lexesAny_char_lparen : LexesAny ['('] [.lparen] := fun r => by
  rw [List.singleton_append, lexesAny_punct (t := .lparen) r (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)]
  generalize lex r = o; cases o <;> rfl
theorem lexesAny_char_rparen : LexesAny [')'] [.rparen] := fun r => by
  rw [List.singleton_append, lexesAny_punct (t := .rparen) r (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)]
  generalize lex r = o; cases o <;> rfl
theorem lexesAny_char_lbrack : LexesAny ['['] [.lbrack] := fun r => by
  rw [List.singleton_append, lexesAny_punct (t := .lbrack) r (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)]
  generalize lex r = o; cases o <;> rfl
theorem lexesAny_char_rbrack : LexesAny [']'] [.rbrack] := fun r => by
  rw [List.singleton_append, lexesAny_punct (t := .rbrack) r (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)]
  generalize lex r = o; cases o <;> rfl
theorem lexesAny_char_lbrace : LexesAny ['{'] [.lbrace] := fun r => by
  rw [List.singleton_append, lexesAny_punct (t := .lbrace) r (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)]
  generalize lex r = o; cases o <;> rfl
theorem lexesAny_char_rbrace : LexesAny ['}'] [.rbrace] := fun r => by
  rw [List.singleton_append, lexesAny_punct (t := .rbrace) r (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)]
  generalize lex r = o; cases o <;> rfl
theorem lexesAny_char_not : LexesAny ['!'] [.not] := fun r => by
  rw [List.singleton_append, lexesAny_punct (t := .not) r (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)]
  generalize lex r = o; cases o <;> rfl
theorem lexesAny_char_and : LexesAny ['&'] [.and] := fun r => by
  rw [List.singleton_append, lexesAny_punct (t := .and) r (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)]
  generalize lex r = o; cases o <;> rfl
theorem lexesAny_char_or : LexesAny ['|'] [.or] := fun r => by
  rw [List.singleton_append, lexesAny_punct (t := .or) r (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)]
  generalize lex r = o; cases o <;> rfl

theorem lexesAny_bodyTok : LexesAny "--BODY--".toList [.body] := fun r => by
  show lex ('-' :: ("-BODY--".toList ++ r)) = _
  rw [lex.eq_def]
  have : "-BODY--".toList.isPrefixOf ("-BODY--".toList ++ r) = true := by
    simp
  simp only [this]
  simp (config := { decide := true })

theorem lexesAny_endTok : LexesAny "--END--".toList [.end] := fun r => by
  show lex ('-' :: ("-END--".toList ++ r)) = _
  rw [lex.eq_def]
  have h1 : "-BODY--".toList.isPrefixOf ("-END--".toList ++ r) = false := by
    simp [List.isPrefixOf]
  have h2 : "-END--".toList.isPrefixOf ("-END--".toList ++ r) = true := by
    simp
  simp only [h1, h2]
  simp (config := { decide := true })

/-! ## Strings -/

/-- The escape of one character in a double-quoted string. -/
def esc (c : Char) : List Char := if c = '"' ∨ c = '\\' then ['\\', c] else [c]

theorem escapeQuoted_toList (s : String) : (escapeQuoted s).toList = s.toList.flatMap esc := by
  unfold escapeQuoted
  rw [String.foldl_eq_foldl_toList]
  suffices ∀ (l : List Char) (acc : String), (l.foldl (fun acc c =>
      if (c == '"' || c == '\\') = true then (acc.push '\\').push c else acc.push c) acc).toList =
      acc.toList ++ l.flatMap esc by simpa using this s.toList ""
  intro l
  induction l with
  | nil => simp
  | cons c l ih =>
    intro acc
    simp only [List.foldl_cons, ih, List.flatMap_cons]
    by_cases h : c = '"' ∨ c = '\\'
    · have : (c == '"' || c == '\\') = true := by
        rcases h with h | h <;> simp [h]
      simp [this, esc, h]
    · have : (c == '"' || c == '\\') = false := by
        simp only [not_or] at h; simp [h.1, h.2]
      simp [this, esc, h]

theorem takeString_esc (l : List Char) (r : List Char) :
    takeString (l.flatMap esc ++ '"' :: r) = some (l, r) := by
  induction l with
  | nil => simp [takeString]
  | cons c l ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    by_cases h : c = '"' ∨ c = '\\'
    · simp only [esc, h, ite_true, List.cons_append, List.nil_append]
      rw [takeString, ih]; rfl
    · simp only [esc, h, ite_false, List.cons_append, List.nil_append]
      simp only [not_or] at h
      rw [takeString, ih]
      · rfl
      · exact h.1
      · intro c' r' hc _; exact h.2 hc

/-- A double-quoted string as our printer writes it. -/
theorem lexesAny_quoted (s : String) :
    LexesAny ('"' :: ((escapeQuoted s).toList ++ ['"'])) [.str s] := by
  intro r
  rw [escapeQuoted_toList, List.cons_append, List.append_assoc, List.singleton_append,
    lex.eq_def]
  simp only [show isSpace '"' = false by decide, show Char.isDigit '"' = false by decide,
    show isIdStart '"' = false by decide, Bool.false_eq_true, ite_false, ite_true]
  split
  · rename_i s' r' heq
    rw [takeString_esc] at heq
    cases heq
    rw [String.ofList_toList]
    generalize lex r = o; cases o <;> rfl
  · rename_i heq
    rw [takeString_esc] at heq
    cases heq

end Hoa
end Ltl2tgba
