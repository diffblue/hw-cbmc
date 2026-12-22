/-
Module: Proofs about the TLA+ scanner

The scanner (`TlaFrontend/Impl/Scanner.lean`) has the properties of
`TlaFrontend/Spec/Scanner.lean`:

* (1) `scanBytes_total`: the loop never runs out of fuel (`fuelFor` = input
  size + 1 suffices, since every match is non-empty, `matchRule_len`).
* (2)–(4) `scanBytes_props` (and `scan_props`, `scanExpression_props`):
  `Spec.ScanProperties`, by the loop invariant `Inv` (`step_inv`,
  `loop_inv`).
* `identsNotReserved_false`, `identTextsAt_false`: (3) and (4) in their
  first, stronger form are false (`WF_IF`, `ℕ`).
-/

import TlaFrontend.Impl.Scanner
import TlaFrontend.Spec.Scanner

namespace TlaFrontend

namespace Scanner

/-! ## Runs of bytes -/

/-- A byte that satisfies a predicate is in the input. -/
theorem satAt_lt {a : Array UInt8} {i : Nat} {p : UInt8 → Bool}
    (h : satAt a i p = true) : i < a.size := by
  unfold satAt at h
  split at h
  · rename_i b hb
    exact (Array.getElem?_eq_some_iff.mp hb).1
  · simp at h

/-- `satAt` in terms of indexing. -/
theorem satAt_iff {a : Array UInt8} {i : Nat} {p : UInt8 → Bool} :
    satAt a i p = true ↔ ∃ h : i < a.size, p a[i] = true := by
  unfold satAt
  split
  · rename_i b hb
    obtain ⟨h1, h2⟩ := Array.getElem?_eq_some_iff.mp hb
    exact ⟨fun hp => ⟨h1, h2 ▸ hp⟩, fun ⟨_, hp⟩ => h2 ▸ hp⟩
  · rename_i hb
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨h1, _⟩
    simp [h1] at hb

/-- A run ends at or after its start. -/
theorem spanEndAux_ge (p : UInt8 → Bool) (a : Array UInt8) :
    ∀ fuel i, i ≤ spanEndAux p a fuel i
  | 0, _ => by simp [spanEndAux]
  | fuel + 1, i => by
    unfold spanEndAux
    split
    · have := spanEndAux_ge p a fuel (i + 1); omega
    · omega

/-- A run ends inside the input. -/
theorem spanEndAux_le (p : UInt8 → Bool) (a : Array UInt8) :
    ∀ fuel i, i ≤ a.size → spanEndAux p a fuel i ≤ a.size
  | 0, _, h => by simpa [spanEndAux] using h
  | fuel + 1, i, h => by
    unfold spanEndAux
    split
    · rename_i hs
      exact spanEndAux_le p a fuel (i + 1) (satAt_lt hs)
    · exact h

/-- Every byte of a run satisfies the predicate. -/
theorem spanEndAux_sat (p : UInt8 → Bool) (a : Array UInt8) :
    ∀ fuel i k, i ≤ k → k < spanEndAux p a fuel i → satAt a k p = true
  | 0, i, k, h1, h2 => by simp [spanEndAux] at h2; omega
  | fuel + 1, i, k, h1, h2 => by
    unfold spanEndAux at h2
    split at h2
    · rename_i hs
      by_cases hk : k = i
      · subst hk; exact hs
      · exact spanEndAux_sat p a fuel (i + 1) k (by omega) h2
    · omega

/-- A run ends at or after its start. -/
theorem spanEnd_ge (p : UInt8 → Bool) (a : Array UInt8) (i : Nat) :
    i ≤ spanEnd p a i := spanEndAux_ge p a _ i

/-- A run ends inside the input. -/
theorem spanEnd_le (p : UInt8 → Bool) (a : Array UInt8) (i : Nat)
    (h : i ≤ a.size) : spanEnd p a i ≤ a.size := spanEndAux_le p a _ i h

/-- Every byte of a run satisfies the predicate. -/
theorem spanEnd_sat {p : UInt8 → Bool} {a : Array UInt8} {i k : Nat}
    (h1 : i ≤ k) (h2 : k < spanEnd p a i) : satAt a k p = true :=
  spanEndAux_sat p a _ i k h1 h2

/-- A run whose first byte satisfies the predicate is not empty. -/
theorem spanEnd_gt {p : UInt8 → Bool} {a : Array UInt8} {i : Nat}
    (h : satAt a i p = true) : i < spanEnd p a i := by
  have hi := satAt_lt h
  unfold spanEnd
  obtain ⟨n, hn⟩ : ∃ n, a.size = n + 1 := ⟨a.size - 1, by omega⟩
  rw [hn]
  unfold spanEndAux
  simp only [h, ite_true]
  have := spanEndAux_ge p a n (i + 1)
  omega

/-- `satAt` of a byte at an offset. -/
theorem satAt_of {a : Array UInt8} {i : Nat} {b : UInt8} {p : UInt8 → Bool}
    (hb : a[i]? = some b) (hp : p b = true) : satAt a i p = true := by
  simp [satAt, hb, hp]

/-- An offset with a byte is inside the input. -/
theorem lt_of_getElem? {a : Array UInt8} {i : Nat} {b : UInt8}
    (hb : a[i]? = some b) : i < a.size :=
  (Array.getElem?_eq_some_iff.mp hb).1

/-- A non-empty byte string at an offset fits in the input. -/
theorem prefixAt_le (a : Array UInt8) :
    ∀ (s : List UInt8) (i : Nat), prefixAt a i s = true → s ≠ [] →
      i + s.length ≤ a.size
  | [], _, _, h => absurd rfl h
  | b :: s, i, h, _ => by
    simp only [prefixAt, Bool.and_eq_true, beq_iff_eq] at h
    have hi := lt_of_getElem? h.1
    cases s with
    | nil => simp; omega
    | cons c s =>
      have := prefixAt_le a (c :: s) (i + 1) h.2 (by simp)
      simp at this ⊢; omega

/-! ## Match lengths -/

/-- The length of a match is positive and the match is inside the input. -/
def LenOk (a : Array UInt8) (i n : Nat) : Prop := 1 ≤ n ∧ i + n ≤ a.size

/-- The match of a non-empty run is `LenOk`. -/
theorem lenOk_span {a : Array UInt8} {i e : Nat} (h1 : i < e) (h2 : e ≤ a.size) :
    LenOk a i (e - i) := by
  unfold LenOk; omega

/-- Every PROLOGUE match is non-empty and inside the input. -/
theorem matchPrologue_len {a : Array UInt8} {i : Nat} {b : UInt8}
    (hb : a[i]? = some b) : LenOk a i (matchPrologue a i b).1 := by
  have hi := lt_of_getElem? hb
  unfold matchPrologue
  split
  · rename_i h
    have h1 := spanEnd_gt (satAt_of hb (p := (· == 45)) h)
    have h2 := spanEnd_le (· == 45) a i (by omega)
    dsimp only
    split <;> exact lenOk_span h1 h2
  · rename_i h
    have h1 := spanEnd_gt (satAt_of hb (p := (· != 45)) (by simpa using h))
    exact lenOk_span h1 (spanEnd_le _ a i (by omega))

/-- Every COMMENT match is non-empty and inside the input. -/
theorem matchComment_len {a : Array UInt8} {i : Nat} {b : UInt8}
    (hb : a[i]? = some b) : LenOk a i (matchComment a i b).1 := by
  have hi := lt_of_getElem? hb
  unfold matchComment
  split
  · rename_i h
    have := satAt_lt (Bool.and_eq_true_iff.mp h).2
    unfold LenOk; simp; omega
  split
  · rename_i h
    have := satAt_lt (Bool.and_eq_true_iff.mp h).2
    unfold LenOk; simp; omega
  split
  · unfold LenOk; simp; omega
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
    have h1 := spanEnd_gt (satAt_of hb (p := fun c => c != 40 && c != 42)
      (by simp [h.1, h.2]))
    exact lenOk_span h1 (spanEnd_le _ a i (by omega))


/-- A string match ends at or after its start. -/
theorem stringEndAux_ge (a : Array UInt8) :
    ∀ fuel i, i ≤ stringEndAux a fuel i
  | 0, _ => by simp [stringEndAux]
  | fuel + 1, i => by
    unfold stringEndAux
    split
    · omega
    · omega
    · omega
    · split
      · omega
      · omega
      · have := stringEndAux_ge a fuel (i + 2); omega
    · have := stringEndAux_ge a fuel (i + 1); omega

/-- A string match ends inside the input. -/
theorem stringEndAux_le (a : Array UInt8) :
    ∀ fuel i, i ≤ a.size → stringEndAux a fuel i ≤ a.size
  | 0, _, h => by simpa [stringEndAux] using h
  | fuel + 1, i, h => by
    unfold stringEndAux
    split
    · exact h
    · rename_i hb; have := lt_of_getElem? hb; omega
    · exact h
    · rename_i hb
      have := lt_of_getElem? hb
      split
      · omega
      · omega
      · exact stringEndAux_le a fuel (i + 2)
          (by have := lt_of_getElem? ‹a[i + 1]? = some _›; omega)
    · exact stringEndAux_le a fuel (i + 1) (lt_of_getElem? ‹a[i]? = some _›)

/-- A proof step match is non-empty and inside the input. -/
theorem matchProofStep_len {a : Array UInt8} {i n : Nat}
    (h : matchProofStep a i = some n) : 1 ≤ n ∧ i + n ≤ a.size := by
  unfold matchProofStep at h
  generalize (if satAt a (i + 1) isDigit = true then spanEnd isDigit a (i + 1)
      else if satAt a (i + 1) (fun b => b == 42 || b == 43) = true then i + 2
      else i + 1) = j at h
  dsimp only at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hj := satAt_lt hc.2
    have hk1 := spanEnd_ge isWordChar a (j + 1)
    have hk2 := spanEnd_le isWordChar a (j + 1) (by omega)
    have hl1 := spanEnd_ge (· == 46) a (spanEnd isWordChar a (j + 1))
    have hl2 := spanEnd_le (· == 46) a (spanEnd isWordChar a (j + 1)) hk2
    omega
  · simp at h

/-- A number or digit identifier match is non-empty and inside the input. -/
theorem matchDigits_bounds {a : Array UInt8} {i : Nat} {b : UInt8}
    (hb : a[i]? = some b) (hd : isDigit b = true) :
    i < (matchDigits a i).1 ∧ (matchDigits a i).1 ≤ a.size := by
  have hi := lt_of_getElem? hb
  have h1 := spanEnd_gt (satAt_of hb hd)
  have h2 := spanEnd_le isDigit a i (by omega)
  unfold matchDigits
  dsimp only
  split
  · rename_i hc
    have := satAt_lt (Bool.and_eq_true_iff.mp hc).2
    have := spanEnd_ge isDigit a (spanEnd isDigit a i + 1)
    have := spanEnd_le isDigit a (spanEnd isDigit a i + 1) (by omega)
    constructor <;> omega
  split
  · rename_i hc
    have := satAt_lt hc
    have := spanEnd_ge isWordChar a (spanEnd isDigit a i + 1)
    have := spanEnd_le isWordChar a (spanEnd isDigit a i + 1) (by omega)
    constructor <;> omega
  · exact ⟨h1, h2⟩

/-- Every match of the Unicode rules is non-empty and inside the input. -/
theorem matchUnicode_len {a : Array UInt8} {i : Nat} {b : UInt8}
    (hb : a[i]? = some b) : LenOk a i (matchUnicode a i b).1 := by
  have hi := lt_of_getElem? hb
  unfold matchUnicode
  generalize hN : (if 0xc0 ≤ b && b ≤ 0xdf && satAt a (i + 1) isContByte then 2
    else if 0xe0 ≤ b && b ≤ 0xef && satAt a (i + 1) isContByte &&
        satAt a (i + 2) isContByte then 3
    else if 0xf0 ≤ b && b ≤ 0xf7 && satAt a (i + 1) isContByte &&
        satAt a (i + 2) isContByte && satAt a (i + 3) isContByte then 4
    else 1) = n
  have hn : 1 ≤ n ∧ i + n ≤ a.size := by
    subst hN
    split
    · rename_i h; simp only [Bool.and_eq_true] at h
      have := satAt_lt h.2; omega
    split
    · rename_i h; simp only [Bool.and_eq_true] at h
      have := satAt_lt h.2; omega
    split
    · rename_i h; simp only [Bool.and_eq_true] at h
      have := satAt_lt h.2; omega
    · omega
  dsimp only
  split
  · unfold LenOk; simp; omega
  · split <;> exact hn

/-- The invariant of the fold in `matchOp`. -/
def OpBest (a : Array UInt8) (i : Nat) : Option (Nat × String) → Prop
  | none => True
  | some (n, txt) => ∃ src, (src, txt) ∈ opTable ∧
      prefixAt a i (bytesOf src) = true ∧ n = src.length

/-- The fold of `matchOp` keeps `OpBest`. -/
theorem matchOp_fold (a : Array UInt8) (i : Nat) :
    ∀ (l : List (String × String)) best, (∀ x ∈ l, x ∈ opTable) →
      OpBest a i best → OpBest a i (l.foldl (opStep a i) best)
  | [], _, _, h => h
  | (src, txt) :: l, best, hl, h => by
    simp only [List.foldl_cons]
    apply matchOp_fold a i l _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have hmem := hl (src, txt) (by simp)
    unfold opStep
    split
    · rename_i hp
      split
      · split
        · exact ⟨src, hmem, hp, rfl⟩
        · assumption
      · exact ⟨src, hmem, hp, rfl⟩
    · exact h

/-- No operator is empty. -/
theorem opTable_nonempty : ∀ x ∈ opTable, 1 ≤ x.1.length := by decide

/-- `bytesOf` has one byte per character. -/
theorem length_bytesOf (s : String) : (bytesOf s).length = s.length := by
  simp [bytesOf, String.length_toList]

/-- An operator match is non-empty, inside the input, and from `opTable`. -/
theorem matchOp_len {a : Array UInt8} {i n : Nat} {s : String}
    (h : matchOp a i = some (n, s)) :
    LenOk a i n ∧ ∃ src, (src, s) ∈ opTable ∧ n = src.length := by
  have hb := matchOp_fold a i opTable none (fun _ h => h) trivial
  unfold matchOp at h
  rw [h] at hb
  obtain ⟨src, hmem, hp, hn⟩ := hb
  have h1 : 1 ≤ src.length := opTable_nonempty _ hmem
  have h2 := prefixAt_le a _ i hp (by
    intro he; have := congrArg List.length he
    rw [length_bytesOf, List.length_nil] at this; omega)
  rw [length_bytesOf] at h2
  exact ⟨⟨by omega, by omega⟩, src, hmem, hn⟩


/-- A fixed-length match whose last byte is in the input is `LenOk`. -/
theorem lenOk_const {a : Array UInt8} {i n : Nat} (h1 : 1 ≤ n)
    (h2 : i + n - 1 < a.size) : LenOk a i n := by
  unfold LenOk; omega

/-- A property of both branches of an `if` holds for the `if`. -/
theorem ite_cases {α : Sort _} {c : Prop} [Decidable c] {x y : α}
    (P : α → Prop) (hx : c → P x) (hy : ¬c → P y) : P (if c then x else y) := by
  by_cases h : c
  · simp only [h, ite_true]; exact hx h
  · simp only [h, ite_false]; exact hy h

/-- Every INITIAL match is non-empty and inside the input. -/
theorem matchInitial_len {a : Array UInt8} {inModule : Bool} {i : Nat}
    {b : UInt8} (hb : a[i]? = some b) :
    LenOk a i (matchInitial a inModule i b).1 := by
  have hi := lt_of_getElem? hb
  let P := fun r : Nat × Action => LenOk a i r.1
  show P _
  unfold matchInitial
  refine ite_cases P (fun h => ?_) (fun _ => ?_)
  · exact lenOk_span (spanEnd_gt (satAt_of hb h)) (spanEnd_le _ a i (by omega))
  refine ite_cases P (fun h0 => ?_) (fun _ => ?_)
  · refine ite_cases P (fun _ => ?_) (fun _ => ?_)
    · exact lenOk_span (spanEnd_gt (satAt_of hb (p := (· != 10))
        (by simp at h0; simp [h0]))) (spanEnd_le _ a i (by omega))
    refine ite_cases P (fun h => ?_) (fun _ => ?_)
    · exact lenOk_const (by omega) (by have := satAt_lt h; omega)
    refine ite_cases P (fun h => ?_) (fun _ => ?_)
    · have hA : satAt a (i + 1) isAlnum = true := by
        obtain ⟨hlt, hp⟩ := satAt_iff.mp h
        exact satAt_iff.mpr ⟨hlt, by simp [isAlnum, hp]⟩
      have h1 := spanEnd_gt hA
      have h2 := spanEnd_le isAlnum a (i + 1) (by omega)
      have h3 := spanEnd_le isLetter a (i + 1) (by omega)
      have h4 := spanEnd_gt (p := isLetter) h
      dsimp only [P]
      split
      · exact lenOk_span (by omega) h2
      · exact lenOk_span (by omega) h3
    · exact lenOk_const (by omega) (by omega)
  refine ite_cases P (fun h => ?_) (fun _ => ?_)
  · exact lenOk_const (by omega)
      (by have := satAt_lt (Bool.and_eq_true_iff.mp h).2; omega)
  refine ite_cases P (fun h => ?_) (fun _ => ?_)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact lenOk_span (by omega) (spanEnd_le _ a i (by omega))
  refine ite_cases P (fun h => ?_) (fun _ => ?_)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ite_cases P (fun _ => ?_) (fun _ => ?_)
    · exact lenOk_span (by omega) (spanEnd_le _ a i (by omega))
    · have := spanEnd_le (· == 61) a i (by omega)
      exact lenOk_const (by omega) (by omega)
  refine ite_cases P (fun _ => ?_) (fun _ => ?_)
  · have h1 := stringEndAux_ge a a.size (i + 1)
    have h2 := stringEndAux_le a a.size (i + 1) (by omega)
    exact lenOk_span (by omega) h2
  refine ite_cases P (fun h => ?_) (fun _ => ?_)
  · simp only [Bool.and_eq_true] at h
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h.2
    dsimp only [P]
    rw [hn]
    exact matchProofStep_len hn
  refine ite_cases P (fun h => ?_) (fun _ => ?_)
  · have := matchDigits_bounds hb h
    exact lenOk_span this.1 this.2
  refine ite_cases P (fun h => ?_) (fun _ => ?_)
  · dsimp only [P]
    exact lenOk_span (spanEnd_gt (satAt_of hb (p := isWordChar)
      (by simp [isWordChar, isAlnum, h]))) (spanEnd_le _ a i (by omega))
  refine ite_cases P (fun h => ?_) (fun _ => ?_)
  · simp only [Bool.and_eq_true] at h
    have h1 := spanEnd_gt h.2
    exact lenOk_span (by omega) (spanEnd_le _ a (i + 1) (by omega))
  refine ite_cases P (fun _ => ?_) (fun _ => ?_)
  · exact matchUnicode_len hb
  · dsimp only [P]
    split
    · rename_i n s hm
      exact (matchOp_len hm).1
    · exact lenOk_const (by omega) (by omega)

/-- Every match is non-empty and inside the input. -/
theorem matchRule_len {a : Array UInt8} {inModule : Bool} {m : Mode} {i : Nat}
    {b : UInt8} (hb : a[i]? = some b) :
    LenOk a i (matchRule a inModule m i b).1 := by
  unfold matchRule
  split
  · exact matchPrologue_len hb
  · exact matchInitial_len hb
  · exact matchComment_len hb


/-- `State.add` keeps the offset. -/
theorem add_off (st : State) (k : TokenKind) (s : String) (l c : Nat) :
    (st.add k s l c).off = st.off := rfl

/-- `State.identifier` keeps the offset. -/
theorem identifier_off (st : State) (w : List UInt8) (l c : Nat) :
    (st.identifier w l c).off = st.off := by
  unfold State.identifier
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

/-- After an action, the offset is the end of the match. -/
theorem runAction_off {a : Array UInt8} {file : String} {st st' : State}
    {act : Action} {m : List UInt8} {e : Nat} {p : Nat × Nat}
    (h : runAction a file st act m e p = .next st') : st'.off = e := by
  unfold runAction at h
  split at h <;> simp only [StepResult.next.injEq, reduceCtorEq] at h
  all_goals first
    | (subst h; rfl)
    | (subst h; exact identifier_off _ _ _ _)
    | skip
  all_goals (repeat' split at h) <;>
    simp only [StepResult.next.injEq, reduceCtorEq] at h <;> subst h <;> rfl

/-- One iteration advances the offset by the length of the match. -/
theorem step_off {a : Array UInt8} {file : String} {inModule : Bool}
    {st st' : State} {b : UInt8} (h : step a file inModule st b = .next st') :
    st'.off = st.off + (matchRule a inModule st.mode st.off b).1 := by
  unfold step at h
  exact runAction_off h

/-- (1) The fuel of the loop suffices: the loop never runs out of fuel. -/
theorem loop_ne_outOfFuel (a : Array UInt8) (file : String) (inModule : Bool) :
    ∀ fuel st, a.size - st.off < fuel →
      loop a file inModule fuel st ≠ .outOfFuel
  | 0, _, h => by omega
  | fuel + 1, st, h => by
    unfold loop
    split
    · rename_i b hb
      have hlen := matchRule_len (inModule := inModule) (m := st.mode) hb
      split
      · rename_i st' hs
        have := step_off hs
        apply loop_ne_outOfFuel a file inModule fuel st'
        unfold LenOk at hlen
        omega
      · simp
      · simp
    · split <;> simp

/-- (1) The scanner is total: the fuel derived from the input size suffices
(`scanArray` never reports `scanner: out of fuel`). -/
theorem scan_never_out_of_fuel (a : Array UInt8) (file : String)
    (inModule : Bool) (line column : Nat) :
    loop a file inModule (fuelFor a) (initState inModule line column) ≠
      .outOfFuel :=
  loop_ne_outOfFuel a file inModule _ _ (by simp [fuelFor, initState])


/-! ## Bytes and ASCII strings -/

/-- `isContByte` in terms of `toNat`. -/
theorem isContByte_iff (b : UInt8) :
    isContByte b = true ↔ 128 ≤ b.toNat ∧ b.toNat < 192 := by
  simp [isContByte, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt]

/-- Byte equality in terms of `toNat`. -/
theorem beq_iff_toNat (b c : UInt8) : (b == c) = true ↔ b.toNat = c.toNat := by
  simp [UInt8.toNat_inj]

/-- An ASCII byte is not a continuation byte. -/
theorem noncont_of_lt {b : UInt8} (h : b.toNat < 128) : isContByte b = false := by
  cases hc : isContByte b
  · rfl
  · have := (isContByte_iff b).mp hc; omega

/-- A UTF-8 lead byte (`11xxxxxx`) is not a continuation byte. -/
theorem noncont_of_ge {b : UInt8} (h : 192 ≤ b.toNat) : isContByte b = false := by
  cases hc : isContByte b
  · rfl
  · have := (isContByte_iff b).mp hc; omega

/-- `isWordChar` in terms of `toNat`. -/
theorem isWordChar_iff (b : UInt8) : isWordChar b = true ↔
    (65 ≤ b.toNat ∧ b.toNat ≤ 90) ∨ (97 ≤ b.toNat ∧ b.toNat ≤ 122) ∨
      (48 ≤ b.toNat ∧ b.toNat ≤ 57) ∨ b.toNat = 95 := by
  simp only [isWordChar, isAlnum, isLetter, isDigit, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, beq_iff_toNat]
  simp only [UInt8.reduceToNat]
  omega

/-- `Char.ofNat` of a byte value is that value. -/
theorem charOfNat_toNat {n : Nat} (h : n < 256) : (Char.ofNat n).toNat = n := by
  have hv : n.isValidChar := Or.inl (by omega)
  simp [Char.ofNat, hv, Char.ofNatAux, Char.toNat]

/-- The characters of `asciiString`. -/
theorem asciiString_toList (l : List UInt8) :
    (asciiString l).toList = l.map fun b => Char.ofNat b.toNat := by
  simp [asciiString]

/-- `asciiString` has the bytes it was made from. -/
theorem bytes_asciiString (l : List UInt8) :
    (asciiString l).toList.map (fun c => c.toNat.toUInt8) = l := by
  rw [asciiString_toList, List.map_map]
  conv => rhs; rw [← List.map_id l]
  apply List.map_congr_left
  intro b _
  simp only [Function.comp, id]
  rw [charOfNat_toNat (UInt8.toNat_lt b)]
  simp [Nat.toUInt8, UInt8.ofNat_toNat]

/-- `asciiString` is injective. -/
theorem eq_bytesOf_of_asciiString {l : List UInt8} {s : String}
    (h : asciiString l = s) : l = bytesOf s := by
  rw [← bytes_asciiString l, h]; rfl

/-- Does the byte list start with an upper-case letter? -/
def upperHead : List UInt8 → Bool
  | x :: _ => 65 ≤ x.toNat && x.toNat ≤ 90
  | [] => false

/-- Every reserved word starts with an upper-case letter (decided). -/
theorem reserved_upperHead : ∀ w ∈ Spec.reservedWords, upperHead (bytesOf w) := by
  decide

/-- Every reserved word starts with an upper-case letter. -/
theorem reserved_upper {w : String} (h : w ∈ Spec.reservedWords) :
    ∃ x r, bytesOf w = x :: r ∧ 65 ≤ x.toNat ∧ x.toNat ≤ 90 := by
  have := reserved_upperHead w h
  revert this
  cases bytesOf w with
  | nil => simp [upperHead]
  | cons x r => simp [upperHead]

/-- The keywords are reserved words. -/
theorem keywords_reserved : ∀ w ∈ keywords, w ∈ Spec.reservedWords := by
  decide

/-- Bytes whose `asciiString` is reserved start with an upper-case letter. -/
theorem asciiString_reserved {l : List UInt8} (h : asciiString l ∈ Spec.reservedWords) :
    ∃ x r, l = x :: r ∧ 65 ≤ x.toNat ∧ x.toNat ≤ 90 := by
  have := reserved_upper h
  rwa [← eq_bytesOf_of_asciiString rfl] at this

/-! ## Bytes of a match -/

/-- The bytes of a match in terms of `List.drop` and `List.take`. -/
theorem extract_toList (a : Array UInt8) (i n : Nat) :
    (a.extract i (i + n)).toList = (a.toList.drop i).take n := by
  rw [Array.toList_extract, List.extract_eq_take_drop]
  congr 1; omega

/-- A non-empty match starts with the byte at its offset. -/
theorem extract_cons {a : Array UInt8} {i n : Nat} {b : UInt8}
    (hb : a[i]? = some b) (hn : 1 ≤ n) :
    ∃ r, (a.extract i (i + n)).toList = b :: r := by
  rw [extract_toList]
  have hi := lt_of_getElem? hb
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hd : a.toList.drop i = b :: a.toList.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons (by simp; omega)]
    congr
    have := (Array.getElem?_eq_some_iff.mp hb).2
    simpa using this
  rw [hd]
  exact ⟨_, rfl⟩

/-- The bytes of an extract satisfy a predicate that holds at each offset. -/
theorem extract_all {a : Array UInt8} {i e : Nat} {p : UInt8 → Bool}
    (h : ∀ k, i ≤ k → k < e → satAt a k p = true) :
    ∀ x ∈ (a.extract i e).toList, p x = true := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  simp only [Array.length_toList, Array.size_extract] at hk
  have := h (i + k) (by omega) (by omega)
  obtain ⟨_, hp⟩ := satAt_iff.mp this
  simpa [Array.getElem_extract] using hp

/-! ## What the matched rule does -/

/-- The match starts with a byte that is not a UTF-8 continuation byte. -/
def HeadOk (m : List UInt8) : Prop := ∃ x r, m = x :: r ∧ isContByte x = false

/-- All bytes are `[A-Za-z0-9_]`. -/
def WordBytes (m : List UInt8) : Prop := ∀ x ∈ m, isWordChar x = true

/-- The text of an IDENT from the match `m`. -/
def IdentText (m : List UInt8) (s : String) : Prop :=
  (WordBytes m ∧ s = asciiString m) ∨
    ∃ u ∈ Spec.unicodeIdents, s = u.1 ∧ m = u.2

/-- The facts about an action and its match `m` that the invariant needs. -/
def ActOk (m : List UInt8) : Action → Prop
  | .tok k s => HeadOk m ∧ k ≠ .endOfFile ∧
      (k = .keyword → s ∈ Spec.reservedWords) ∧
      (k = .ident → s ∉ Spec.reservedWords ∧ IdentText m s)
  | .ident => WordBytes m ∧ m ≠ [] ∧ asciiString m ∉ keywords
  | .string => HeadOk m
  | .moduleEnd => HeadOk m
  | .header => HeadOk m
  | _ => True

/-- A non-empty match that starts with a non-continuation byte is `HeadOk`. -/
theorem headOk {a : Array UInt8} {i n : Nat} {b : UInt8} (hb : a[i]? = some b)
    (hn : 1 ≤ n) (hc : isContByte b = false) :
    HeadOk (a.extract i (i + n)).toList := by
  obtain ⟨r, hr⟩ := extract_cons hb hn
  exact ⟨b, r, hr, hc⟩

/-- `ActOk` of a token that is neither END_OF_FILE, KEYWORD nor IDENT. -/
theorem actOk_tok {m : List UInt8} {k : TokenKind} {s : String} (hm : HeadOk m)
    (hk1 : k ≠ .endOfFile) (hk2 : k ≠ .keyword) (hk3 : k ≠ .ident) :
    ActOk m (.tok k s) :=
  ⟨hm, hk1, fun h => absurd h hk2, fun h => absurd h hk3⟩

/-- The kinds and texts of the Unicode table (decided). -/
theorem unicodeTable_ok : ∀ e ∈ unicodeTable, e.2.1 ≠ .endOfFile ∧
    e.2.1 ≠ .keyword ∧
    (e.2.1 = .ident → (e.2.2, e.1) ∈ Spec.unicodeIdents ∧
      e.2.2 ∉ Spec.reservedWords) := by
  decide

/-- The Unicode rules are `ActOk`. -/
theorem matchUnicode_act {a : Array UInt8} {i : Nat} {b : UInt8}
    (hb : a[i]? = some b) :
    ActOk (a.extract i (i + (matchUnicode a i b).1)).toList
      (matchUnicode a i b).2 := by
  have hlen := matchUnicode_len hb
  unfold matchUnicode at hlen ⊢
  generalize hN : (if 0xc0 ≤ b && b ≤ 0xdf && satAt a (i + 1) isContByte then 2
    else if 0xe0 ≤ b && b ≤ 0xef && satAt a (i + 1) isContByte &&
        satAt a (i + 2) isContByte then 3
    else if 0xf0 ≤ b && b ≤ 0xf7 && satAt a (i + 1) isContByte &&
        satAt a (i + 2) isContByte && satAt a (i + 3) isContByte then 4
    else 1) = n at hlen ⊢
  have hn0 : 1 ≤ n := by
    subst hN; split; omega; split; omega; split <;> omega
  clear hlen
  dsimp only
  split
  · trivial
  · rename_i hn1
    have hb2 : 192 ≤ b.toNat := by
      subst hN
      simp only [beq_iff_eq] at hn1
      split at hn1
      · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq,
          UInt8.le_iff_toNat_le] at h; simp only [UInt8.reduceToNat] at h; omega
      split at hn1
      · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq,
          UInt8.le_iff_toNat_le] at h; simp only [UInt8.reduceToNat] at h; omega
      split at hn1
      · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq,
          UInt8.le_iff_toNat_le] at h; simp only [UInt8.reduceToNat] at h; omega
      · exact absurd rfl hn1
    split
    · rename_i _ src k s hf
      have hmem := List.mem_of_find?_eq_some hf
      have heq : src = (a.extract i (i + n)).toList := by
        simpa using List.find?_some hf
      have hok := unicodeTable_ok _ hmem
      simp only at hok heq
      refine ⟨headOk hb hn0 (noncont_of_ge hb2), hok.1,
        fun h => absurd h hok.2.1, fun h => ⟨(hok.2.2 h).2, ?_⟩⟩
      exact Or.inr ⟨_, (hok.2.2 h).1, rfl, heq.symm⟩
    · trivial


/-- Byte equality as `toNat` equality. -/
theorem toNat_of_beq {b : UInt8} {n : UInt8} (h : (b == n) = true) :
    b.toNat = n.toNat := (beq_iff_toNat b n).mp h

/-- The INITIAL rules are `ActOk`. -/
theorem matchInitial_act {a : Array UInt8} {inModule : Bool} {i : Nat}
    {b : UInt8} (hb : a[i]? = some b) :
    ActOk (a.extract i (i + (matchInitial a inModule i b).1)).toList
      (matchInitial a inModule i b).2 := by
  have hi := lt_of_getElem? hb
  have hlen := matchInitial_len (inModule := inModule) hb
  revert hlen
  let P := fun r : Nat × Action =>
    LenOk a i r.1 → ActOk (a.extract i (i + r.1)).toList r.2
  show P _
  unfold matchInitial
  refine ite_cases P (fun _ => ?_) (fun _ => ?_)
  · intro _; trivial
  refine ite_cases P (fun h0 => ?_) (fun _ => ?_)
  · have hc : isContByte b = false := noncont_of_lt (by
      have := toNat_of_beq h0; simp at this; omega)
    refine ite_cases P (fun _ => ?_) (fun _ => ?_)
    · intro _; trivial
    refine ite_cases P (fun _ => ?_) (fun _ => ?_)
    · intro hl; exact actOk_tok (headOk hb hl.1 hc) nofun nofun nofun
    refine ite_cases P (fun _ => ?_) (fun _ => ?_)
    · dsimp only [P]
      split
      · intro hl; exact actOk_tok (headOk hb hl.1 hc) nofun nofun nofun
      · intro hl; exact actOk_tok (headOk hb hl.1 hc) nofun nofun nofun
    · intro hl; exact actOk_tok (headOk hb hl.1 hc) nofun nofun nofun
  refine ite_cases P (fun _ => ?_) (fun _ => ?_)
  · intro _; trivial
  refine ite_cases P (fun h => ?_) (fun _ => ?_)
  · have hc : isContByte b = false := noncont_of_lt (by
      simp only [Bool.and_eq_true] at h
      have := toNat_of_beq h.1; simp at this; omega)
    intro hl; exact actOk_tok (headOk hb hl.1 hc) nofun nofun nofun
  refine ite_cases P (fun h => ?_) (fun _ => ?_)
  · have hc : isContByte b = false := noncont_of_lt (by
      simp only [Bool.and_eq_true] at h
      have := toNat_of_beq h.1; simp at this; omega)
    refine ite_cases P (fun _ => ?_) (fun _ => ?_)
    · intro hl; exact headOk hb hl.1 hc
    · intro hl; exact actOk_tok (headOk hb hl.1 hc) nofun nofun nofun
  refine ite_cases P (fun h => ?_) (fun _ => ?_)
  · have hc : isContByte b = false := noncont_of_lt (by
      have := toNat_of_beq h; simp at this; omega)
    intro hl; exact headOk hb hl.1 hc
  refine ite_cases P (fun h => ?_) (fun _ => ?_)
  · have hc : isContByte b = false := noncont_of_lt (by
      simp only [Bool.and_eq_true] at h
      have := toNat_of_beq h.1; simp at this; omega)
    intro hl; exact actOk_tok (headOk hb hl.1 hc) nofun nofun nofun
  refine ite_cases P (fun h => ?_) (fun _ => ?_)
  · -- digits
    have hd : isDigit b = true := h
    have hbd : 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
      simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq,
        UInt8.le_iff_toNat_le] at hd
      simpa using hd
    have hc : isContByte b = false := noncont_of_lt (by omega)
    have hbounds := matchDigits_bounds hb hd
    dsimp only [P]
    generalize hM : matchDigits a i = md at hbounds ⊢
    obtain ⟨e, isId⟩ := md
    dsimp only at hbounds ⊢
    have he : i + (e - i) = e := by omega
    rw [he]
    intro hl
    cases isId
    · exact actOk_tok (by have := headOk hb hl.1 hc; rwa [he] at this)
        nofun nofun nofun
    · -- a digit identifier: [0-9]+[A-Za-z_][A-Za-z0-9_]*
      obtain ⟨r, hr⟩ := extract_cons hb hl.1
      rw [he] at hr
      have hword : WordBytes (a.extract i e).toList := by
        unfold matchDigits at hM
        dsimp only at hM
        split at hM
        · simp at hM
        split at hM
        · rename_i _ hl2
          simp only [Prod.mk.injEq] at hM
          obtain ⟨rfl, -⟩ := hM
          apply extract_all
          intro k hk1 hk2
          by_cases hk : k < spanEnd isDigit a i
          · obtain ⟨hlt, hp⟩ := satAt_iff.mp (spanEnd_sat hk1 hk)
            exact satAt_iff.mpr ⟨hlt, by
              simp only [isWordChar, isAlnum, hp, Bool.or_true, Bool.true_or]⟩
          by_cases hk' : k = spanEnd isDigit a i
          · subst hk'
            obtain ⟨hlt, hp⟩ := satAt_iff.mp hl2
            exact satAt_iff.mpr ⟨hlt, by
              simp only [Bool.or_eq_true] at hp
              rcases hp with hp | hp <;> simp [isWordChar, isAlnum, hp]⟩
          · exact spanEnd_sat (by omega) hk2
        · simp at hM
      refine ⟨⟨b, r, hr, hc⟩, nofun, nofun, fun _ => ⟨?_, Or.inl ⟨hword, rfl⟩⟩⟩
      intro hres
      obtain ⟨x, r', hx, hx1, _⟩ := asciiString_reserved hres
      rw [hr] at hx
      simp only [List.cons.injEq] at hx
      obtain ⟨hx2, -⟩ := hx
      subst hx2
      omega
  refine ite_cases P (fun h => ?_) (fun _ => ?_)
  · -- letters: keyword or identifier
    have hbl : (65 ≤ b.toNat ∧ b.toNat ≤ 90) ∨ (97 ≤ b.toNat ∧ b.toNat ≤ 122) := by
      simp only [isLetter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        UInt8.le_iff_toNat_le] at h
      simpa using h
    have hc : isContByte b = false := noncont_of_lt (by omega)
    have hwb : isWordChar b = true := by simp [isWordChar, isAlnum, h]
    have he1 := spanEnd_gt (satAt_of hb hwb)
    dsimp only [P]
    have he : i + (spanEnd isWordChar a i - i) = spanEnd isWordChar a i := by omega
    rw [he]
    intro hl
    split
    · rename_i hk
      exact ⟨by have := headOk hb hl.1 hc; rwa [he] at this, nofun,
        fun _ => keywords_reserved _ (List.contains_iff_mem.mp hk), nofun⟩
    · rename_i hk
      refine ⟨extract_all (fun k hk1 hk2 => spanEnd_sat hk1 hk2), ?_, ?_⟩
      · obtain ⟨r, hr⟩ := extract_cons hb (n := spanEnd isWordChar a i - i) (by omega)
        rw [he] at hr; rw [hr]; simp
      · intro hm; exact hk (List.contains_iff_mem.mpr hm)
  refine ite_cases P (fun h => ?_) (fun _ => ?_)
  · -- "_"[A-Za-z0-9_][A-Za-z0-9_]*
    simp only [Bool.and_eq_true] at h
    have hb95 := toNat_of_beq h.1
    simp only [UInt8.reduceToNat] at hb95
    have he1 := spanEnd_gt h.2
    dsimp only [P]
    have he : i + (spanEnd isWordChar a (i + 1) - i) = spanEnd isWordChar a (i + 1) := by
      omega
    rw [he]
    intro _
    obtain ⟨r, hr⟩ := extract_cons hb (n := spanEnd isWordChar a (i + 1) - i) (by omega)
    rw [he] at hr
    refine ⟨extract_all (fun k hk1 hk2 => ?_), by rw [hr]; simp, ?_⟩
    · by_cases hk : k = i
      · subst hk
        have : b = 95 := UInt8.toNat_inj.mp (by simpa using hb95)
        exact satAt_of hb (by simp [isWordChar, this])
      · exact spanEnd_sat (by omega) hk2
    · intro hm
      obtain ⟨x, r', hx, hx1, _⟩ := asciiString_reserved (keywords_reserved _ hm)
      rw [hr] at hx
      simp only [List.cons.injEq] at hx
      obtain ⟨hx2, -⟩ := hx
      subst hx2
      omega
  refine ite_cases P (fun _ => ?_) (fun _ => ?_)
  · intro _; exact matchUnicode_act hb
  · rename_i hge
    have hc : isContByte b = false := noncont_of_lt (by
      simp only [ge_iff_le, UInt8.le_iff_toNat_le] at hge
      simp at hge; omega)
    dsimp only [P]
    split
    · intro hl; exact actOk_tok (headOk hb hl.1 hc) nofun nofun nofun
    · intro _; trivial


/-- The PROLOGUE rules are `ActOk`. -/
theorem matchPrologue_act {a : Array UInt8} {i : Nat} {b : UInt8}
    (hb : a[i]? = some b) :
    ActOk (a.extract i (i + (matchPrologue a i b).1)).toList
      (matchPrologue a i b).2 := by
  have hlen := matchPrologue_len hb
  revert hlen
  unfold matchPrologue
  split
  · rename_i h
    have hc : isContByte b = false := noncont_of_lt (by
      have := toNat_of_beq h; simp at this; omega)
    dsimp only
    split
    · intro hl; exact headOk hb hl.1 hc
    · intro _; trivial
  · intro _; trivial

/-- The COMMENT rules are `ActOk`. -/
theorem matchComment_act {a : Array UInt8} {i : Nat} {b : UInt8} :
    ActOk (a.extract i (i + (matchComment a i b).1)).toList
      (matchComment a i b).2 := by
  unfold matchComment
  split
  · trivial
  split
  · trivial
  split <;> trivial

/-- Every rule is `ActOk`. -/
theorem matchRule_act {a : Array UInt8} {inModule : Bool} {m : Mode} {i : Nat}
    {b : UInt8} (hb : a[i]? = some b) :
    ActOk (a.extract i (i + (matchRule a inModule m i b).1)).toList
      (matchRule a inModule m i b).2 := by
  unfold matchRule
  split
  · exact matchPrologue_act hb
  · exact matchInitial_act hb
  · exact matchComment_act


/-! ## Positions -/

/-- `p` is at or before `q` in (line, column) order. -/
def PosLe (p q : Nat × Nat) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

/-- `p` is strictly before `q` in (line, column) order. -/
def PosLt (p q : Nat × Nat) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

/-- The position of a token. -/
def tpos (t : Token) : Nat × Nat := (t.line, t.column)

/-- `PosLe` is reflexive. -/
theorem posLe_refl (p : Nat × Nat) : PosLe p p := Or.inr ⟨rfl, Nat.le_refl _⟩

/-- `PosLe` is transitive. -/
theorem posLe_trans {p q r : Nat × Nat} (h1 : PosLe p q) (h2 : PosLe q r) :
    PosLe p r := by
  unfold PosLe at *; omega

/-- `PosLt` followed by `PosLe`. -/
theorem posLt_of_lt_le {p q r : Nat × Nat} (h1 : PosLt p q) (h2 : PosLe q r) :
    PosLt p r := by
  unfold PosLe PosLt at *; omega

/-- `PosLe` followed by `PosLt`. -/
theorem posLt_of_le_lt {p q r : Nat × Nat} (h1 : PosLe p q) (h2 : PosLt q r) :
    PosLt p r := by
  unfold PosLe PosLt at *; omega

/-- The implementation's position step is the specification's. -/
theorem advanceByte_eq : advanceByte = Spec.nextPos := by
  funext p b
  unfold advanceByte Spec.nextPos
  have h10 : (b == 10) = true ↔ b.toNat = 10 := beq_iff_toNat b 10
  by_cases h1 : b.toNat = 10
  · simp [h10.mpr h1, h1]
  · have : (b == 10) = false := by
      cases hb : (b == 10)
      · rfl
      · exact absurd (h10.mp hb) h1
    rw [this]
    simp only [h1, Bool.false_eq_true, ite_false]
    by_cases h2 : isContByte b = true
    · simp [h2, (isContByte_iff b).mp h2]
    · have h2' : ¬(128 ≤ b.toNat ∧ b.toNat < 192) := fun h => h2 ((isContByte_iff b).mpr h)
      simp [h2, h2']

/-- `advance` is `Spec.posAfter`. -/
theorem advance_eq (p : Nat × Nat) (l : List UInt8) :
    advance p l = Spec.posAfter p.1 p.2 l := by
  unfold advance Spec.posAfter
  rw [advanceByte_eq]

/-- A byte never moves the position back. -/
theorem nextPos_le (p : Nat × Nat) (b : UInt8) : PosLe p (Spec.nextPos p b) := by
  unfold Spec.nextPos PosLe
  split
  · simp
  split
  · simp
  · simp

/-- Bytes never move the position back. -/
theorem foldl_nextPos_le (p : Nat × Nat) (l : List UInt8) :
    PosLe p (l.foldl Spec.nextPos p) := by
  induction l generalizing p with
  | nil => exact posLe_refl p
  | cons b l ih => exact posLe_trans (nextPos_le p b) (ih _)

/-- A non-continuation byte moves the position forward. -/
theorem nextPos_lt {p : Nat × Nat} {b : UInt8} (h : isContByte b = false) :
    PosLt p (Spec.nextPos p b) := by
  unfold Spec.nextPos PosLt
  split
  · simp
  split
  · rename_i h2; exact absurd ((isContByte_iff b).mpr h2) (by simp [h])
  · simp

/-- A match never moves the position back. -/
theorem advance_le (p : Nat × Nat) (m : List UInt8) : PosLe p (advance p m) := by
  rw [advance_eq]; exact foldl_nextPos_le p m

/-- A `HeadOk` match moves the position forward. -/
theorem advance_lt {p : Nat × Nat} {m : List UInt8} (h : HeadOk m) :
    PosLt p (advance p m) := by
  obtain ⟨x, r, rfl, hx⟩ := h
  rw [advance_eq]
  exact posLt_of_lt_le (nextPos_lt hx) (foldl_nextPos_le _ r)

/-- A word byte moves one column to the right. -/
theorem word_nextPos {p : Nat × Nat} {b : UInt8} (h : isWordChar b = true) :
    Spec.nextPos p b = (p.1, p.2 + 1) := by
  have := (isWordChar_iff b).mp h
  unfold Spec.nextPos
  have h1 : ¬b.toNat = 10 := by omega
  have h2 : ¬(128 ≤ b.toNat ∧ b.toNat < 192) := by omega
  simp only [h1, h2, ite_false]

/-- Word bytes move one column each. -/
theorem word_foldl (p : Nat × Nat) (m : List UInt8) (h : WordBytes m) :
    m.foldl Spec.nextPos p = (p.1, p.2 + m.length) := by
  induction m generalizing p with
  | nil => simp
  | cons b m ih =>
    simp only [List.foldl_cons]
    rw [word_nextPos (h b (by simp)), ih _ (fun x hx => h x (by simp [hx]))]
    simp; omega

/-- `Spec.posAfter` of a concatenation. -/
theorem posAfter_append (l c : Nat) (x y : List UInt8) :
    Spec.posAfter l c (x ++ y) =
      Spec.posAfter (Spec.posAfter l c x).1 (Spec.posAfter l c x).2 y := by
  simp [Spec.posAfter, List.foldl_append]


/-! ## The loop invariant -/

/-- The invariant of the tokens so far, with `q` the current position. -/
structure TokInv (input : List UInt8) (l0 c0 : Nat) (ts : Array Token)
    (q : Nat × Nat) : Prop where
  sorted : ts.toList.Pairwise Spec.Before
  before : ∀ t ∈ ts.toList, PosLt (tpos t) q
  noEof : ∀ t ∈ ts.toList, t.kind ≠ .endOfFile
  kw : Spec.KeywordsReserved ts
  idres : Spec.IdentsNotReservedExceptSubscripts ts
  idpos : Spec.IdentPositionsSound input l0 c0 ts

/-- No tokens satisfy the invariant. -/
theorem tokInv_empty (input : List UInt8) (l0 c0 : Nat) (q : Nat × Nat) :
    TokInv input l0 c0 #[] q :=
  ⟨by simp, by simp, by simp, by simp [Spec.KeywordsReserved],
   fun i h => by simp at h, by simp [Spec.IdentPositionsSound]⟩

/-- The invariant holds at later positions. -/
theorem tokInv_mono {input : List UInt8} {l0 c0 : Nat} {ts : Array Token}
    {q q' : Nat × Nat} (h : TokInv input l0 c0 ts q) (hq : PosLe q q') :
    TokInv input l0 c0 ts q' :=
  { h with before := fun t ht => posLt_of_lt_le (h.before t ht) hq }

/-- Appending a token that satisfies the conditions keeps the invariant. -/
theorem tokInv_push {input : List UInt8} {l0 c0 : Nat} {ts : Array Token}
    {q q' : Nat × Nat} {t : Token} (h : TokInv input l0 c0 ts q)
    (hq : PosLe q (tpos t)) (hlt : PosLt (tpos t) q')
    (heof : t.kind ≠ .endOfFile)
    (hkw : t.kind = .keyword → t.text ∈ Spec.reservedWords)
    (hres : t.kind = .ident → t.text ∈ Spec.reservedWords →
      ∃ h0 : 0 < ts.size, Spec.FairnessSubscript (ts[ts.size - 1]'(by omega)) t)
    (hid : t.kind = .ident → Spec.IdentSound input l0 c0 t) :
    TokInv input l0 c0 (ts.push t) q' where
  sorted := by
    rw [Array.toList_push, List.pairwise_append]
    refine ⟨h.sorted, List.pairwise_singleton _ _, ?_⟩
    intro u hu v hv
    simp only [List.mem_singleton] at hv
    subst hv
    exact posLt_of_lt_le (h.before u hu) hq
  before := by
    intro u hu
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact posLt_of_lt_le (h.before u hu) (posLe_trans hq (Or.elim hlt
        (fun h => Or.inl h) (fun h => Or.inr ⟨h.1, Nat.le_of_lt h.2⟩)))
    · exact hlt
  noEof := by
    intro u hu
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact h.noEof u hu
    · exact heof
  kw := by
    intro u hu
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact h.kw u hu
    · exact hkw
  idres := by
    intro i hi hk hr
    rw [Array.size_push] at hi
    by_cases hlt' : i < ts.size
    · rw [Array.getElem_push_lt hlt'] at hk hr
      obtain ⟨h0, hf⟩ := h.idres i hlt' hk hr
      refine ⟨h0, ?_⟩
      rw [Array.getElem_push_lt hlt', Array.getElem_push_lt (by omega)]
      exact hf
    · have hieq : i = ts.size := by omega
      subst hieq
      rw [Array.getElem_push_eq] at hk hr
      obtain ⟨h0, hf⟩ := hres hk hr
      refine ⟨h0, ?_⟩
      rw [Array.getElem_push_eq, Array.getElem_push_lt (by omega)]
      exact hf
  idpos := by
    intro u hu
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact h.idpos u hu
    · exact hid

/-- The loop invariant: the offset, the position of the offset, and the
tokens. -/
structure Inv (a : Array UInt8) (l0 c0 : Nat) (st : State) : Prop where
  off_le : st.off ≤ a.size
  pos : Spec.posAfter l0 c0 (a.toList.take st.off) = (st.line, st.column)
  toks : TokInv a.toList l0 c0 st.tokens (st.line, st.column)


/-- A suffix of a match occurs at its position. -/
theorem occursAt_sub {input : List UInt8} {l0 c0 off n j : Nat}
    {q : Nat × Nat} (hpos : Spec.posAfter l0 c0 (input.take off) = q)
    (hn : off + n ≤ input.length) (hj : j ≤ n) (t : Token)
    (ht : (t.line, t.column) =
      Spec.posAfter q.1 q.2 (((input.drop off).take n).take j)) :
    Spec.OccursAt input l0 c0 t (((input.drop off).take n).drop j) := by
  refine ⟨off + j, ?_, ?_⟩
  · rw [List.take_add, posAfter_append, hpos, ht, List.take_take,
      Nat.min_eq_left hj]
  · rw [List.drop_take, List.drop_drop]
    have : (List.take (n - j) (List.drop (off + j) input)).length = n - j := by
      simp; omega
    rw [this]

/-- An IDENT made from word bytes at its position is `IdentSound`. -/
theorem identSound_ascii {input : List UInt8} {l0 c0 : Nat} {t : Token}
    {m : List UInt8} (hw : WordBytes m) (ht : t.text = asciiString m)
    (hocc : Spec.OccursAt input l0 c0 t m) : Spec.IdentSound input l0 c0 t := by
  left
  refine ⟨?_, ?_⟩
  · intro c hc
    rw [ht, asciiString_toList] at hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    have := (isWordChar_iff x).mp (hw x hx)
    rw [charOfNat_toNat (UInt8.toNat_lt x)]
    omega
  · rw [ht, bytes_asciiString]; exact hocc

/-- The bytes of `WF_`. -/
theorem bytesOf_WF : bytesOf "WF_" = [87, 70, 95] := by decide
/-- The bytes of `SF_`. -/
theorem bytesOf_SF : bytesOf "SF_" = [83, 70, 95] := by decide

/-- The reserved words are the keywords, `WF_` and `SF_`. -/
theorem reserved_split {s : String} (h : s ∈ Spec.reservedWords) :
    s ∈ keywords ∨ s = "WF_" ∨ s = "SF_" := by
  have : Spec.reservedWords = keywords ++ ["WF_", "SF_"] := by decide
  rw [this] at h
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  exact h

/-- A word that is reserved but not a keyword is `WF_` or `SF_`. -/
theorem ident_whole {m : List UInt8} (hk : asciiString m ∉ keywords)
    (hr : asciiString m ∈ Spec.reservedWords) :
    m = [87, 70, 95] ∨ m = [83, 70, 95] := by
  rcases reserved_split hr with h | h | h
  · exact absurd h hk
  · left; rw [eq_bytesOf_of_asciiString h, bytesOf_WF]
  · right; rw [eq_bytesOf_of_asciiString h, bytesOf_SF]

/-- The string of the bytes of `WF_`. -/
theorem asciiString_WF : asciiString [87, 70, 95] = "WF_" := by decide
/-- The string of the bytes of `SF_`. -/
theorem asciiString_SF : asciiString [83, 70, 95] = "SF_" := by decide

/-- The tokens that `identifier` adds keep the invariant. -/
theorem identifier_inv {input : List UInt8} {l0 c0 : Nat} {st : State}
    {m : List UInt8} {l c : Nat}
    (hI : TokInv input l0 c0 st.tokens (l, c))
    (hw : WordBytes m) (hne : m ≠ []) (hk : asciiString m ∉ keywords)
    (hocc : ∀ j ≤ m.length, ∀ t : Token, (t.line, t.column) = (l, c + j) →
      Spec.OccursAt input l0 c0 t (m.drop j)) :
    TokInv input l0 c0 (st.identifier m l c).tokens (l, c + m.length) := by
  have hlen : 1 ≤ m.length := by
    cases m with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have whole : (∀ w0 rest, m = w0 :: 70 :: 95 :: rest → w0 ≠ 87 ∧ w0 ≠ 83) →
      TokInv input l0 c0 (st.add .ident (asciiString m) l c).tokens
        (l, c + m.length) := by
    intro hnot
    apply tokInv_push (t := Token.mk .ident (asciiString m) l c st.pending)
      (q' := (l, c + m.length)) hI
      (posLe_refl _) (Or.inr ⟨rfl, by simp [tpos]; omega⟩) nofun nofun
    · intro _ hr
      rcases ident_whole hk hr with h | h
      · exact absurd rfl (hnot 87 [] h).1
      · exact absurd rfl (hnot 83 [] h).2
    · intro _
      exact identSound_ascii hw rfl (by simpa using hocc 0 (by omega) _ rfl)
  unfold State.identifier
  split
  · rename_i w0 rest
    split
    · rename_i hw0
      have hkw : asciiString [w0, 70, 95] = "WF_" ∨ asciiString [w0, 70, 95] = "SF_" := by
        simp only [Bool.or_eq_true, beq_iff_eq] at hw0
        rcases hw0 with rfl | rfl
        · exact Or.inl asciiString_WF
        · exact Or.inr asciiString_SF
      have hI1 := tokInv_push
        (t := Token.mk .keyword (asciiString [w0, 70, 95]) l c st.pending)
        (q' := (l, c + 3)) hI
        (posLe_refl _) (Or.inr ⟨rfl, by simp [tpos]⟩) nofun
        (fun _ => by rcases hkw with h | h <;> simp [h, Spec.reservedWords]) nofun nofun
      split
      · rename_i hrest
        have : rest = [] := by simpa using hrest
        subst this
        exact hI1
      · rename_i hrest
        have hrl : 1 ≤ rest.length := by
          cases rest with
          | nil => simp at hrest
          | cons _ _ => simp
        apply tokInv_push (t := Token.mk .ident (asciiString rest) l (c + 3) "")
          (q' := (l, c + (w0 :: 70 :: 95 :: rest).length)) hI1
          (posLe_refl _) (Or.inr ⟨rfl, by simp [tpos]; omega⟩) nofun nofun
        · intro _ _
          refine ⟨by simp, ?_⟩
          simp only [Array.size_push, Nat.add_sub_cancel,
            Array.getElem_push_eq]
          refine ⟨rfl, hkw, rfl, rfl⟩
        · intro _
          have hw' : WordBytes rest := fun x hx => hw x (by simp [hx])
          exact identSound_ascii hw' rfl (by simpa using hocc 3 (by simp) _ rfl)
    · rename_i hw0
      exact whole (fun w0' rest' h => by
        simp only [List.cons.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hw0
        exact hw0)
  · rename_i hnm
    exact whole (fun w0 rest h => absurd h (hnm w0 rest))


/-- An IDENT with an `IdentText` at its position is `IdentSound`. -/
theorem identSound_of_identText {input : List UInt8} {l0 c0 : Nat} {t : Token}
    {m : List UInt8} (h : IdentText m t.text)
    (hocc : Spec.OccursAt input l0 c0 t m) : Spec.IdentSound input l0 c0 t := by
  rcases h with ⟨hw, ht⟩ | ⟨u, hu, ht, hm⟩
  · exact identSound_ascii hw ht hocc
  · exact Or.inr ⟨u, hu, ht, hm ▸ hocc⟩

/-- `State.identifier` keeps the position. -/
theorem identifier_pos (st : State) (w : List UInt8) (l c : Nat) :
    ((st.identifier w l c).line, (st.identifier w l c).column) =
      (st.line, st.column) := by
  unfold State.identifier
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

/-- One iteration keeps the invariant. -/
theorem step_inv {a : Array UInt8} {file : String} {inModule : Bool}
    {st st' : State} {b : UInt8} {l0 c0 : Nat} (hI : Inv a l0 c0 st)
    (hb : a[st.off]? = some b)
    (h : step a file inModule st b = .next st' ∨
      step a file inModule st b = .stop st') : Inv a l0 c0 st' := by
  have hlen := matchRule_len (inModule := inModule) (m := st.mode) hb
  have hact := matchRule_act (inModule := inModule) (m := st.mode) hb
  unfold step at h
  generalize matchRule a inModule st.mode st.off b = r at hlen hact h
  obtain ⟨n, act⟩ := r
  dsimp only at hlen hact h
  obtain ⟨hn1, hn2⟩ := hlen
  have hmeq := extract_toList a st.off n
  generalize hm : (a.extract st.off (st.off + n)).toList = m at hact h hmeq
  have hmlen : m.length = n := by
    rw [hmeq]; simp; omega
  have hpos : Spec.posAfter l0 c0 (a.toList.take (st.off + n)) =
      advance (st.line, st.column) m := by
    rw [List.take_add, posAfter_append, hI.pos, advance_eq, hmeq]
  have hmono := advance_le (st.line, st.column) m
  have hT : TokInv a.toList l0 c0 st.tokens (st.line, st.column) := hI.toks
  have hocc0 : ∀ t : Token, (t.line, t.column) = (st.line, st.column) →
      Spec.OccursAt a.toList l0 c0 t m := by
    intro t ht
    have := occursAt_sub (j := 0) hI.pos (by simp; omega) (Nat.zero_le n) t
      (by simp [ht, Spec.posAfter])
    simpa [hmeq] using this
  have mk : ∀ st'' : State, st''.off = st.off + n →
      (st''.line, st''.column) = advance (st.line, st.column) m →
      TokInv a.toList l0 c0 st''.tokens (advance (st.line, st.column) m) →
      Inv a l0 c0 st'' := by
    intro st'' h1 h2 h3
    exact ⟨by omega, by rw [h1, hpos, h2], h2 ▸ h3⟩
  have hlt : HeadOk m → PosLt (st.line, st.column) (advance (st.line, st.column) m) :=
    advance_lt
  cases act with
  | skip =>
    simp only [runAction, reduceCtorEq, or_false, StepResult.next.injEq] at h
    subst h
    exact mk _ rfl rfl (tokInv_mono hT hmono)
  | tok k s =>
    simp only [runAction, reduceCtorEq, or_false, StepResult.next.injEq] at h
    subst h
    obtain ⟨hh, heof, hkw, hid⟩ := hact
    refine mk _ rfl rfl (tokInv_push hT (posLe_refl _) (hlt hh) heof hkw ?_ ?_)
    · intro hk hr; exact absurd hr (hid hk).1
    · intro hk; exact identSound_of_identText (hid hk).2 (hocc0 _ rfl)
  | ident =>
    simp only [runAction, reduceCtorEq, or_false, StepResult.next.injEq] at h
    subst h
    obtain ⟨hw, hne, hk⟩ := hact
    have hadv : advance (st.line, st.column) m = (st.line, st.column + m.length) := by
      rw [advance_eq]; exact word_foldl _ m hw
    refine mk _ (identifier_off _ _ _ _) (identifier_pos _ _ _ _) ?_
    rw [hadv]
    refine identifier_inv ?_ hw hne hk ?_
    · exact hT
    intro j hj t ht
    have := occursAt_sub (j := j) hI.pos (by simp; omega) (by omega) t (by
      rw [ht, ← hmeq]
      have hw' : WordBytes (m.take j) := fun x hx => hw x (List.mem_of_mem_take hx)
      rw [Spec.posAfter, word_foldl _ _ hw']
      simp; omega)
    rwa [← hmeq] at this
  | lineComment =>
    simp only [runAction] at h
    split at h <;>
      simp only [reduceCtorEq, or_false, StepResult.next.injEq] at h <;> subst h <;>
      exact mk _ rfl rfl (tokInv_mono hT hmono)
  | string =>
    simp only [runAction] at h
    split at h
    · simp only [reduceCtorEq, or_false, StepResult.next.injEq] at h
      subst h
      exact mk _ rfl rfl (tokInv_push hT (posLe_refl _) (hlt hact) nofun nofun
        nofun nofun)
    · simp at h
  | moduleEnd =>
    simp only [runAction, reduceCtorEq, false_or, StepResult.stop.injEq] at h
    subst h
    exact mk _ rfl rfl (tokInv_push hT (posLe_refl _) (hlt hact) nofun nofun
      nofun nofun)
  | header =>
    simp only [runAction, reduceCtorEq, or_false, StepResult.next.injEq] at h
    subst h
    exact mk _ rfl rfl (tokInv_push hT (posLe_refl _) (hlt hact) nofun nofun
      nofun nofun)
  | commentOpen =>
    simp only [runAction, reduceCtorEq, or_false, StepResult.next.injEq] at h
    subst h
    exact mk _ rfl rfl (tokInv_mono hT hmono)
  | commentNest =>
    simp only [runAction] at h
    split at h <;>
      simp only [reduceCtorEq, or_false, StepResult.next.injEq] at h <;> subst h <;>
      exact mk _ rfl rfl (tokInv_mono hT hmono)
  | commentClose =>
    simp only [runAction] at h
    split at h
    · simp only [reduceCtorEq, or_false, StepResult.next.injEq] at h
      subst h
      exact mk _ rfl rfl (tokInv_mono hT hmono)
    · split at h <;>
        simp only [reduceCtorEq, or_false, StepResult.next.injEq] at h <;> subst h <;>
        exact mk _ rfl rfl (tokInv_mono hT hmono)
  | error msg =>
    simp [runAction] at h


/-- The loop keeps the invariant. -/
theorem loop_inv {a : Array UInt8} {file : String} {inModule : Bool}
    {l0 c0 : Nat} : ∀ fuel (st st' : State), Inv a l0 c0 st →
      loop a file inModule fuel st = .done st' → Inv a l0 c0 st'
  | 0, _, _, _, h => by simp [loop] at h
  | fuel + 1, st, st', hI, h => by
    unfold loop at h
    split at h
    · rename_i b hb
      split at h
      · rename_i st'' hs
        exact loop_inv fuel st'' st' (step_inv hI hb (Or.inl hs)) h
      · rename_i st'' hs
        simp only [LoopResult.done.injEq] at h
        subst h
        exact step_inv hI hb (Or.inr hs)
      · simp at h
    · split at h
      · simp at h
      · simp at h
      · simp only [LoopResult.done.injEq] at h
        subst h
        exact hI

/-- The initial state satisfies the invariant. -/
theorem initState_inv (a : Array UInt8) (inModule : Bool) (l0 c0 : Nat) :
    Inv a l0 c0 (initState inModule l0 c0) :=
  ⟨Nat.zero_le _, by simp [initState, Spec.posAfter], tokInv_empty _ _ _ _⟩

/-- The properties of the tokens when END_OF_FILE is appended. -/
theorem props_of_tokInv {input : List UInt8} {l0 c0 : Nat} {ts : Array Token}
    {q : Nat × Nat} (h : TokInv input l0 c0 ts q) (t : Token) (hq : tpos t = q)
    (heof : t.kind = .endOfFile) : Spec.ScanProperties input l0 c0 (ts.push t) := by
  refine ⟨?_, ⟨ts.toList, t, Array.toList_push, heof, h.noEof⟩, ?_, ?_, ?_⟩
  · unfold Spec.PositionsIncreasing
    rw [Array.toList_push, List.pairwise_append]
    refine ⟨h.sorted, List.pairwise_singleton _ _, ?_⟩
    intro u hu v hv
    simp only [List.mem_singleton] at hv
    subst hv
    have := h.before u hu
    rw [← hq] at this
    exact this
  · intro u hu
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact h.kw u hu
    · intro hk; rw [heof] at hk; cases hk
  · intro i hi hk hr
    rw [Array.size_push] at hi
    by_cases hlt' : i < ts.size
    · rw [Array.getElem_push_lt hlt'] at hk hr
      obtain ⟨h0, hf⟩ := h.idres i hlt' hk hr
      refine ⟨h0, ?_⟩
      rw [Array.getElem_push_lt hlt', Array.getElem_push_lt (by omega)]
      exact hf
    · have hieq : i = ts.size := by omega
      subst hieq
      rw [Array.getElem_push_eq, heof] at hk
      cases hk
  · intro u hu
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact h.idpos u hu
    · intro hk; rw [heof] at hk; cases hk

/-- (2), (3), (4): the result of the scanner on a byte array has the
properties of `Spec.ScanProperties`. -/
theorem scanArray_props {a : Array UInt8} {file : String} {inModule : Bool}
    {line column : Nat} {ts : Array Token}
    (h : scanArray a file inModule line column = .ok ts) :
    Spec.ScanProperties a.toList line column ts := by
  unfold scanArray at h
  split at h
  · rename_i st hl
    simp only [Except.ok.injEq] at h
    subst h
    have hI := loop_inv _ _ _ (initState_inv a inModule line column) hl
    exact props_of_tokInv hI.toks _ rfl rfl
  · simp at h
  · simp at h

end Scanner

/-- (1) `scanBytes` is total: it never runs out of fuel, so every result is
either the tokens or a lexical error of the C++ scanner. -/
theorem scanBytes_total (text : ByteArray) (file : String) (inModule : Bool)
    (line column : Nat) :
    Scanner.loop text.data file inModule (Scanner.fuelFor text.data)
      (Scanner.initState inModule line column) ≠ .outOfFuel :=
  Scanner.scan_never_out_of_fuel _ _ _ _ _

/-- (2)–(4): the tokens produced by `scanBytes` are in strictly increasing
position order, END_OF_FILE is last and unique, keywords are reserved words,
an IDENT is a reserved word only as the subscript of `WF_`/`SF_`, and every
IDENT's text occurs in the input at its position (ℕ, ℤ, ℝ aside). -/
theorem scanBytes_props {text : ByteArray} {file : String} {inModule : Bool}
    {line column : Nat} {ts : Array Token}
    (h : scanBytes text file inModule line column = .ok ts) :
    Spec.ScanProperties text.data.toList line column ts :=
  Scanner.scanArray_props h

/-- The properties for `tla_scan`. -/
theorem scan_props {text : ByteArray} {file : String} {ts : Array Token}
    (h : scan text file = .ok ts) : Spec.ScanProperties text.data.toList 1 1 ts :=
  scanBytes_props h

/-- The properties for `tla_scan_expression`. -/
theorem scanExpression_props {text : ByteArray} {file : String}
    {line column : Nat} {ts : Array Token}
    (h : scanExpression text file line column = .ok ts) :
    Spec.ScanProperties text.data.toList line column ts :=
  scanBytes_props h


/-! ## The properties as first stated are false -/

/-- (3) as first stated is false: in `WF_IF` (C++: `identifier` splits off
`WF_` and makes the rest an IDENT without a keyword check), `IF` is an IDENT. -/
theorem scan_WF_IF :
    scanExpression "WF_IF".toUTF8 "f" 1 1 =
      .ok #[⟨.keyword, "WF_", 1, 1, ""⟩, ⟨.ident, "IF", 1, 4, ""⟩,
        ⟨.endOfFile, "end of file", 1, 6, ""⟩] := by
  rfl

/-- (3) as first stated, `Spec.IdentsNotReserved`, does not hold. -/
theorem identsNotReserved_false :
    ∃ text ts, scanExpression text "f" 1 1 = .ok ts ∧ ¬Spec.IdentsNotReserved ts :=
  ⟨_, _, scan_WF_IF, fun h => h ⟨.ident, "IF", 1, 4, ""⟩ (by simp) rfl (by decide)⟩

/-- ℕ is the IDENT `Nat`, whose text is not in the input. -/
theorem scan_Nat :
    scanExpression "ℕ".toUTF8 "f" 1 1 =
      .ok #[⟨.ident, "Nat", 1, 1, ""⟩, ⟨.endOfFile, "end of file", 1, 2, ""⟩] := by
  rfl

/-- (4) without the exception for ℕ, ℤ, ℝ, `Spec.IdentTextsAt`, does not
hold. -/
theorem identTextsAt_false :
    ∃ text ts, scanExpression text "f" 1 1 = .ok ts ∧
      ¬Spec.IdentTextsAt text.data.toList 1 1 ts := by
  refine ⟨_, _, scan_Nat, fun h => ?_⟩
  obtain ⟨_, off, _, hocc⟩ := h ⟨.ident, "Nat", 1, 1, ""⟩ (by simp) rfl
  have hd : ("ℕ".toUTF8.data.toList) = [0xe2, 0x84, 0x95] := by decide
  have ht : ("Nat".toList.map fun c => c.toNat.toUInt8) = [78, 97, 116] := by decide
  simp only [hd, ht] at hocc
  rcases off with _ | _ | _ | off <;> simp at hocc

end TlaFrontend
