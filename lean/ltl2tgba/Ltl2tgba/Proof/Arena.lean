/-
Module: Proofs — shared edge labels

For an arena whose tables are consistent (`Arena.Ok`), the arena
operations compute exactly the `Bdd` operations: `toBdd` of a result is
the `Bdd` operation applied to `toBdd` of the arguments, and the result
arena is again consistent and extends the argument arena (`Arena.Ext`), so
identifiers keep their trees.  The key fact is that consistent arenas
share nodes perfectly: two identifiers with the same tree are equal
(`toBdd_inj`), which lets `mkNode` compare identifiers where `Bdd.mk`
compares trees.  The cache needs only that every entry it holds is a
correct result, so an overwritten or reset entry costs nothing.
-/

import Std.Data.HashMap.Lemmas
import Ltl2tgba.Impl.Arena

namespace Ltl2tgba
namespace Arena

/-- The `Bdd` operation of an operation code. -/
def opSpec : Nat → Bdd → Bdd → Bdd
  | 0, a, b => a.and b
  | 1, a, b => a.or b
  | 2, a, b => a.andNot b
  | _, a, _ => a.not

/-- An identifier of an arena. -/
def Valid (a : Arena) (i : Nat) : Prop := i < a.size

/-- The tables of an arena are consistent. -/
structure Ok (a : Arena) : Prop where
  szl : a.los.size = a.vars.size
  szh : a.his.size = a.vars.size
  szc : a.cvs.size = a.cks.size
  child : ∀ i, 2 ≤ i → i < a.size → a.lo i < i ∧ a.hi i < i
  uniqS : ∀ k i, a.uniq[k]? = some i →
    2 ≤ i ∧ i < a.size ∧ packable (a.var i) (a.lo i) (a.hi i) = true ∧
      pack (a.var i) (a.lo i) (a.hi i) = k
  bigS : ∀ t i, a.uniqBig[t]? = some i → 2 ≤ i ∧ i < a.size ∧ (a.var i, a.lo i, a.hi i) = t
  uniqC : ∀ i, 2 ≤ i → i < a.size →
    (packable (a.var i) (a.lo i) (a.hi i) = true →
      a.uniq[pack (a.var i) (a.lo i) (a.hi i)]? = some i) ∧
    (packable (a.var i) (a.lo i) (a.hi i) = false →
      a.uniqBig[(a.var i, a.lo i, a.hi i)]? = some i)
  cache : ∀ j c, a.cks.getD j 0 = c + 1 → ∀ op x y, op < 4 → small x y = true →
    code op x y = c → x < a.size ∧ y < a.size ∧ a.cvs.getD j 0 < a.size ∧
      a.toBdd (a.cvs.getD j 0) = opSpec op (a.toBdd x) (a.toBdd y)

/-- `b` has the nodes of `a`, and maybe more. -/
structure Ext (a b : Arena) : Prop where
  size_le : a.size ≤ b.size
  var_eq : ∀ i, 2 ≤ i → i < a.size → b.var i = a.var i
  lo_eq : ∀ i, 2 ≤ i → i < a.size → b.lo i = a.lo i
  hi_eq : ∀ i, 2 ≤ i → i < a.size → b.hi i = a.hi i

theorem Ext.refl (a : Arena) : Ext a a :=
  ⟨Nat.le_refl _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Ext.trans {a b c : Arena} (h1 : Ext a b) (h2 : Ext b c) : Ext a c :=
  ⟨Nat.le_trans h1.size_le h2.size_le,
    fun i h hi => by rw [h2.var_eq i h (Nat.lt_of_lt_of_le hi h1.size_le), h1.var_eq i h hi],
    fun i h hi => by rw [h2.lo_eq i h (Nat.lt_of_lt_of_le hi h1.size_le), h1.lo_eq i h hi],
    fun i h hi => by rw [h2.hi_eq i h (Nat.lt_of_lt_of_le hi h1.size_le), h1.hi_eq i h hi]⟩

theorem two_le_size (a : Arena) : 2 ≤ a.size := Nat.le_add_left _ _

theorem toBdd_zero (a : Arena) : a.toBdd 0 = .ff := by
  rw [toBdd.eq_1]; simp

theorem toBdd_one (a : Arena) : a.toBdd 1 = .tt := by
  rw [toBdd.eq_1]; simp

theorem toBdd_node {a : Arena} (hok : Ok a) {i : Nat} (h2 : 2 ≤ i) (hi : i < a.size) :
    a.toBdd i = .node (a.var i) (a.toBdd (a.lo i)) (a.toBdd (a.hi i)) := by
  rw [toBdd.eq_1]
  have hc := hok.child i h2 hi
  simp [show i ≠ 0 by omega, show i ≠ 1 by omega, hc.1, hc.2]

/-- Extension keeps the trees of identifiers. -/
theorem Ext.toBdd_eq {a b : Arena} (he : Ext a b) :
    ∀ i, i < a.size → b.toBdd i = a.toBdd i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    rw [toBdd.eq_1, toBdd.eq_1 (a := a)]
    by_cases h0 : i = 0
    · simp [h0]
    by_cases h1 : i = 1
    · simp [h1]
    have h2 : 2 ≤ i := by omega
    simp only [h0, h1, ↓reduceIte, he.var_eq i h2 hi, he.lo_eq i h2 hi, he.hi_eq i h2 hi]
    split
    · rename_i hc
      rw [ih _ hc.1 (by omega), ih _ hc.2 (by omega)]
    · rfl

theorem toBdd_ne_ff {a : Arena} (hok : Ok a) {i : Nat} (hi : i < a.size) (h0 : i ≠ 0) :
    a.toBdd i ≠ .ff := by
  by_cases h1 : i = 1
  · subst h1; rw [toBdd_one]; simp
  · rw [toBdd_node hok (by omega) hi]; simp

theorem toBdd_eq_ff {a : Arena} (hok : Ok a) {i : Nat} (hi : i < a.size) :
    a.toBdd i = .ff ↔ i = 0 := by
  constructor
  · intro h; exact Classical.byContradiction fun h0 => toBdd_ne_ff hok hi h0 h
  · intro h; subst h; exact toBdd_zero a

/-- Consistent arenas share nodes perfectly. -/
theorem toBdd_inj {a : Arena} (hok : Ok a) :
    ∀ n i j, i + j < n → i < a.size → j < a.size → a.toBdd i = a.toBdd j → i = j := by
  intro n
  induction n with
  | zero => intro i j h; omega
  | succ n ih =>
    intro i j hn hi hj he
    by_cases hi0 : i = 0
    · subst hi0; rw [toBdd_zero] at he
      exact ((toBdd_eq_ff hok hj).mp he.symm).symm
    by_cases hj0 : j = 0
    · subst hj0; rw [toBdd_zero] at he
      exact (toBdd_eq_ff hok hi).mp he
    by_cases hi1 : i = 1
    · subst hi1; rw [toBdd_one] at he
      by_cases hj1 : j = 1
      · exact hj1.symm
      · rw [toBdd_node hok (by omega) hj] at he; cases he
    by_cases hj1 : j = 1
    · subst hj1; rw [toBdd_one, toBdd_node hok (by omega) hi] at he; cases he
    have hci := hok.child i (by omega) hi
    have hcj := hok.child j (by omega) hj
    rw [toBdd_node hok (by omega) hi, toBdd_node hok (by omega) hj] at he
    injection he with hv hl hh
    have hl' := ih _ _ (by omega) (by omega) (by omega) hl
    have hh' := ih _ _ (by omega) (by omega) (by omega) hh
    have hui := hok.uniqC i (by omega) hi
    have huj := hok.uniqC j (by omega) hj
    rw [hv, hl', hh'] at hui
    cases hp : packable (a.var j) (a.lo j) (a.hi j)
    · have := (hui.2 hp).symm.trans (huj.2 hp); cases this; rfl
    · have := (hui.1 hp).symm.trans (huj.1 hp); cases this; rfl

theorem toBdd_inj' {a : Arena} (hok : Ok a) {i j : Nat} (hi : i < a.size) (hj : j < a.size) :
    a.toBdd i = a.toBdd j ↔ i = j :=
  ⟨toBdd_inj hok (i + j + 1) i j (by omega) hi hj, fun h => h ▸ rfl⟩

/-! ## Adding a node -/

theorem push_vars (a : Arena) (v l h : Nat) : (a.push v l h).vars = a.vars.push v := by
  unfold push; dsimp only; split <;> rfl

theorem push_los (a : Arena) (v l h : Nat) : (a.push v l h).los = a.los.push l := by
  unfold push; dsimp only; split <;> rfl

theorem push_his (a : Arena) (v l h : Nat) : (a.push v l h).his = a.his.push h := by
  unfold push; dsimp only; split <;> rfl

theorem push_uniq (a : Arena) (v l h : Nat) : (a.push v l h).uniq = a.uniq := by
  unfold push; dsimp only; split <;> rfl

theorem push_uniqBig (a : Arena) (v l h : Nat) : (a.push v l h).uniqBig = a.uniqBig := by
  unfold push; dsimp only; split <;> rfl

theorem push_size (a : Arena) (v l h : Nat) : (a.push v l h).size = a.size + 1 := by
  simp [size, push_vars]

theorem getD_push_lt (xs : Array Nat) (x i : Nat) (hi : i < xs.size) :
    (xs.push x).getD i 0 = xs.getD i 0 := by
  simp [Array.getElem?_push, show i ≠ xs.size by omega]

theorem getD_push_eq (xs : Array Nat) (x : Nat) : (xs.push x).getD xs.size 0 = x := by
  simp

theorem push_var (a : Arena) (v l h i : Nat) (h2 : 2 ≤ i) (hi : i < a.size) :
    (a.push v l h).var i = a.var i := by
  simp only [var, push_vars]; exact getD_push_lt _ _ _ (by simp [size] at hi; omega)

theorem push_lo {a : Arena} (hok : Ok a) (v l h i : Nat) (h2 : 2 ≤ i) (hi : i < a.size) :
    (a.push v l h).lo i = a.lo i := by
  simp only [lo, push_los]; exact getD_push_lt _ _ _ (by simp [size] at hi; rw [hok.szl]; omega)

theorem push_hi {a : Arena} (hok : Ok a) (v l h i : Nat) (h2 : 2 ≤ i) (hs : i < a.size) :
    (a.push v l h).hi i = a.hi i := by
  simp only [Arena.hi, push_his]
  exact getD_push_lt _ _ _ (by simp [size] at hs; rw [hok.szh]; omega)

theorem push_var_new (a : Arena) (v l h : Nat) : (a.push v l h).var a.size = v := by
  simp only [var, push_vars, size, Nat.add_sub_cancel]; exact getD_push_eq _ _

theorem push_lo_new {a : Arena} (hok : Ok a) (v l h : Nat) : (a.push v l h).lo a.size = l := by
  simp only [lo, push_los, size, Nat.add_sub_cancel]; rw [← hok.szl]; exact getD_push_eq _ _

theorem push_hi_new {a : Arena} (hok : Ok a) (v l h : Nat) : (a.push v l h).hi a.size = h := by
  simp only [Arena.hi, push_his, size, Nat.add_sub_cancel]; rw [← hok.szh]; exact getD_push_eq _ _

theorem push_ext {a : Arena} (hok : Ok a) (v l h : Nat) : Ext a (a.push v l h) :=
  ⟨by rw [push_size]; omega, fun i h2 hi => push_var a v l h i h2 hi,
    fun i h2 hi => push_lo hok v l h i h2 hi, fun i h2 hi => push_hi hok v l h i h2 hi⟩

/-- The cache of `push`: unchanged, or emptied. -/
theorem push_cache (a : Arena) (v l h : Nat) :
    ((a.push v l h).cks = a.cks ∧ (a.push v l h).cvs = a.cvs) ∨
      (∀ j, (a.push v l h).cks.getD j 0 = 0) ∧
        (a.push v l h).cvs.size = (a.push v l h).cks.size := by
  unfold push
  dsimp only
  split
  · right; constructor
    · intro j; simp [Array.getElem?_replicate]; split <;> rfl
    · simp
  · left; exact ⟨rfl, rfl⟩

/-! ## The cache -/

theorem code_inj {op x y op' x' y' : Nat} (hop : op < 4) (hop' : op' < 4)
    (hs : small x y = true) (hs' : small x' y' = true) (he : code op x y = code op' x' y') :
    op = op' ∧ x = x' ∧ y = y' := by
  simp only [small, Bool.and_eq_true, decide_eq_true_eq] at hs hs'
  simp only [code] at he
  omega

/-- A hit of the cache is a correct result. -/
theorem cached_spec {a : Arena} (hok : Ok a) {op x y z : Nat} (hop : op < 4)
    (hc : a.cached op x y = some z) :
    x < a.size ∧ y < a.size ∧ z < a.size ∧ a.toBdd z = opSpec op (a.toBdd x) (a.toBdd y) := by
  unfold cached at hc
  split at hc
  · rename_i hs
    dsimp only at hc
    split at hc
    · rename_i he
      cases hc
      exact hok.cache _ _ he op x y hop hs rfl
    · cases hc
  · cases hc

/-- Two arenas with the same nodes. -/
structure Same (a b : Arena) : Prop where
  vars : b.vars = a.vars
  los : b.los = a.los
  his : b.his = a.his
  uniq : b.uniq = a.uniq
  uniqBig : b.uniqBig = a.uniqBig

theorem Same.ext {a b : Arena} (h : Same a b) : Ext a b :=
  ⟨by simp [size, h.vars], fun _ _ _ => by simp [var, h.vars],
    fun _ _ _ => by simp [lo, h.los], fun _ _ _ => by simp [Arena.hi, h.his]⟩

theorem Same.size_eq {a b : Arena} (h : Same a b) : b.size = a.size := by simp [size, h.vars]

theorem Same.var_eq {a b : Arena} (h : Same a b) (i : Nat) : b.var i = a.var i := by
  simp [var, h.vars]

theorem Same.lo_eq {a b : Arena} (h : Same a b) (i : Nat) : b.lo i = a.lo i := by
  simp [lo, h.los]

theorem Same.hi_eq {a b : Arena} (h : Same a b) (i : Nat) : b.hi i = a.hi i := by
  simp [Arena.hi, h.his]

/-- An arena with the nodes of a consistent one is consistent when its
cache is. -/
theorem Same.ok {a b : Arena} (hok : Ok a) (h : Same a b) (hc : b.cvs.size = b.cks.size)
    (hcache : ∀ j c, b.cks.getD j 0 = c + 1 → ∀ op x y, op < 4 → small x y = true →
      code op x y = c → x < a.size ∧ y < a.size ∧ b.cvs.getD j 0 < a.size ∧
        a.toBdd (b.cvs.getD j 0) = opSpec op (a.toBdd x) (a.toBdd y)) : Ok b where
  szl := by rw [h.los, h.vars]; exact hok.szl
  szh := by rw [h.his, h.vars]; exact hok.szh
  szc := hc
  child := by
    intro i h2 hi; rw [h.lo_eq, h.hi_eq]; rw [h.size_eq] at hi; exact hok.child i h2 hi
  uniqS := by
    intro k i hk; rw [h.uniq] at hk; rw [h.size_eq, h.var_eq, h.lo_eq, h.hi_eq]
    exact hok.uniqS k i hk
  bigS := by
    intro t i hk; rw [h.uniqBig] at hk; rw [h.size_eq, h.var_eq, h.lo_eq, h.hi_eq]
    exact hok.bigS t i hk
  uniqC := by
    intro i h2 hi; rw [h.size_eq] at hi; rw [h.var_eq, h.lo_eq, h.hi_eq, h.uniq, h.uniqBig]
    exact hok.uniqC i h2 hi
  cache := by
    intro j c hj op x y hop hs hcode
    obtain ⟨hx, hy, hz, ht⟩ := hcache j c hj op x y hop hs hcode
    rw [h.size_eq]
    refine ⟨hx, hy, hz, ?_⟩
    rw [h.ext.toBdd_eq _ hz, h.ext.toBdd_eq _ hx, h.ext.toBdd_eq _ hy]
    exact ht

theorem remember_same (a : Arena) (op x y z : Nat) : Same a (a.remember op x y z) := by
  unfold remember; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Remembering a correct result keeps the arena consistent. -/
theorem remember_ok {a : Arena} (hok : Ok a) {op x y z : Nat} (hop : op < 4)
    (hx : x < a.size) (hy : y < a.size) (hz : z < a.size)
    (ht : a.toBdd z = opSpec op (a.toBdd x) (a.toBdd y)) : Ok (a.remember op x y z) := by
  refine (remember_same a op x y z).ok hok ?_ ?_
  · unfold remember; split
    · simp [Array.size_setIfInBounds, hok.szc]
    · exact hok.szc
  · intro j c hj op' x' y' hop' hs' hcode
    by_cases hs : small x y = true
    · simp only [remember, hs, ↓reduceIte, Array.set!_eq_setIfInBounds,
        Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at hj ⊢
      by_cases hij : slot a.cks.size (code op x y) = j
      · subst hij
        by_cases hb : slot a.cks.size (code op x y) < a.cks.size
        · have hb' : slot a.cks.size (code op x y) < a.cvs.size := by rw [hok.szc]; exact hb
          simp only [hb, hb', ↓reduceIte, Option.getD_some] at hj ⊢
          have hcc : c = code op x y := by omega
          subst hcc
          obtain ⟨rfl, rfl, rfl⟩ := code_inj hop' hop hs' hs hcode
          exact ⟨hx, hy, hz, ht⟩
        · simp [hb] at hj
      · simp only [hij, ↓reduceIte] at hj ⊢
        have := hok.cache j c (by simpa using hj) op' x' y' hop' hs' hcode
        simpa using this
    · simp only [remember, hs] at hj ⊢
      exact hok.cache j c hj op' x' y' hop' hs' hcode

/-! ## Nodes -/

theorem pack_inj {v l h v' l' h' : Nat} (hp : packable v l h = true)
    (hp' : packable v' l' h' = true) (he : pack v l h = pack v' l' h') :
    v = v' ∧ l = l' ∧ h = h' := by
  simp only [packable, Bool.and_eq_true, decide_eq_true_eq] at hp hp'
  simp only [pack] at he
  omega

/-- What `node` promises. -/
def NodeSpec (a : Arena) (v l h : Nat) (r : Nat × Arena) : Prop :=
  Ok r.2 ∧ Ext a r.2 ∧ 2 ≤ r.1 ∧ r.1 < r.2.size ∧
    r.2.toBdd r.1 = .node v (a.toBdd l) (a.toBdd h)

/-- The cache of an arena after `push`, with the nodes of `b`. -/
theorem push_cache_ok {a b : Arena} (hok : Ok a) (v l h : Nat) (he : Ext a b)
    (hk : b.cks = (a.push v l h).cks) (hv : b.cvs = (a.push v l h).cvs) :
    ∀ j c, b.cks.getD j 0 = c + 1 → ∀ op x y, op < 4 → small x y = true →
      code op x y = c → x < b.size ∧ y < b.size ∧ b.cvs.getD j 0 < b.size ∧
        b.toBdd (b.cvs.getD j 0) = opSpec op (b.toBdd x) (b.toBdd y) := by
  intro j c hj op x y hop hs hcode
  rw [hk] at hj; rw [hv]
  rcases push_cache a v l h with ⟨h1, h2⟩ | ⟨h1, _⟩
  · rw [h1] at hj; rw [h2]
    obtain ⟨hx, hy, hz, ht⟩ := hok.cache j c hj op x y hop hs hcode
    refine ⟨Nat.lt_of_lt_of_le hx he.size_le, Nat.lt_of_lt_of_le hy he.size_le,
      Nat.lt_of_lt_of_le hz he.size_le, ?_⟩
    rw [he.toBdd_eq _ hz, he.toBdd_eq _ hx, he.toBdd_eq _ hy]; exact ht
  · rw [h1] at hj; omega

theorem node_spec {a : Arena} (hok : Ok a) (v l h : Nat) (hl : l < a.size) (hh : h < a.size) :
    NodeSpec a v l h (a.node v l h) := by
  unfold node
  by_cases hp : packable v l h = true
  · simp only [hp, ↓reduceIte]
    split
    · rename_i i hi
      obtain ⟨h2, hs, hpi, hpk⟩ := hok.uniqS _ i hi
      obtain ⟨rfl, rfl, rfl⟩ := pack_inj hpi hp hpk
      exact ⟨hok, Ext.refl a, h2, hs, toBdd_node hok h2 hs⟩
    · rename_i hnone
      let p := a.push v l h
      let b : Arena := { p with uniq := p.uniq.insert (pack v l h) a.size }
      have hbv : ∀ i, b.var i = p.var i := fun _ => rfl
      have hbl : ∀ i, b.lo i = p.lo i := fun _ => rfl
      have hbh : ∀ i, b.hi i = p.hi i := fun _ => rfl
      have hbs : b.size = a.size + 1 := push_size a v l h
      have hext : Ext a b := ⟨by omega, fun i h2 hi => (hbv i).trans (push_var a v l h i h2 hi),
        fun i h2 hi => (hbl i).trans (push_lo hok v l h i h2 hi),
        fun i h2 hi => (hbh i).trans (push_hi hok v l h i h2 hi)⟩
      have hnew : b.var a.size = v ∧ b.lo a.size = l ∧ b.hi a.size = h :=
        ⟨push_var_new a v l h, push_lo_new hok v l h, push_hi_new hok v l h⟩
      have hokb : Ok b := {
        szl := by
          show (p.los).size = (p.vars).size
          simp [p, push_los, push_vars, hok.szl]
        szh := by
          show (p.his).size = (p.vars).size
          simp [p, push_his, push_vars, hok.szh]
        szc := by
          show p.cvs.size = p.cks.size
          rcases push_cache a v l h with ⟨h1, h2⟩ | ⟨_, h2⟩
          · rw [h1, h2]; exact hok.szc
          · exact h2
        child := by
          intro i h2 hi
          by_cases hia : i < a.size
          · rw [hext.lo_eq i h2 hia, hext.hi_eq i h2 hia]; exact hok.child i h2 hia
          · have : i = a.size := by omega
            subst this; rw [hnew.2.1, hnew.2.2]; exact ⟨hl, hh⟩
        uniqS := by
          intro k i hk
          simp only [b, p, push_uniq, Std.HashMap.getElem?_insert, beq_iff_eq] at hk
          split at hk
          · rename_i hkk
            cases hk; subst hkk
            rw [hnew.1, hnew.2.1, hnew.2.2]
            exact ⟨two_le_size a, by omega, hp, rfl⟩
          · obtain ⟨h2, hs, hpi, hpk⟩ := hok.uniqS k i hk
            rw [hext.var_eq i h2 hs, hext.lo_eq i h2 hs, hext.hi_eq i h2 hs]
            exact ⟨h2, by omega, hpi, hpk⟩
        bigS := by
          intro t i hk
          have hk' : a.uniqBig[t]? = some i := by simpa [b, p, push_uniqBig] using hk
          obtain ⟨h2, hs, ht⟩ := hok.bigS t i hk'
          rw [hext.var_eq i h2 hs, hext.lo_eq i h2 hs, hext.hi_eq i h2 hs]
          exact ⟨h2, by omega, ht⟩
        uniqC := by
          intro i h2 hi
          by_cases hia : i < a.size
          · rw [hext.var_eq i h2 hia, hext.lo_eq i h2 hia, hext.hi_eq i h2 hia]
            obtain ⟨hc1, hc2⟩ := hok.uniqC i h2 hia
            constructor
            · intro hpi
              simp only [b, p, push_uniq, Std.HashMap.getElem?_insert, beq_iff_eq]
              split
              · rename_i hkk
                rw [hkk, hc1 hpi] at hnone; cases hnone
              · exact hc1 hpi
            · intro hpi
              simpa [b, p, push_uniqBig] using hc2 hpi
          · have : i = a.size := by omega
            subst this
            rw [hnew.1, hnew.2.1, hnew.2.2]
            constructor
            · intro _
              simp [b, p, push_uniq]
            · intro hpf; rw [hp] at hpf; cases hpf
        cache := push_cache_ok hok v l h hext rfl rfl }
      show NodeSpec a v l h (a.size, b)
      refine ⟨hokb, hext, two_le_size a, by show a.size < b.size; omega, ?_⟩
      show b.toBdd a.size = _
      rw [toBdd_node hokb (two_le_size a) (by omega), hnew.1, hnew.2.1, hnew.2.2,
        hext.toBdd_eq _ hl, hext.toBdd_eq _ hh]
  · simp only [Bool.not_eq_true] at hp
    simp only [hp, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i i hi
      obtain ⟨h2, hs, ht⟩ := hok.bigS _ i hi
      simp only [Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl, rfl⟩ := ht
      exact ⟨hok, Ext.refl a, h2, hs, toBdd_node hok h2 hs⟩
    · rename_i hnone
      let p := a.push v l h
      let b : Arena := { p with uniqBig := p.uniqBig.insert (v, l, h) a.size }
      have hbv : ∀ i, b.var i = p.var i := fun _ => rfl
      have hbl : ∀ i, b.lo i = p.lo i := fun _ => rfl
      have hbh : ∀ i, b.hi i = p.hi i := fun _ => rfl
      have hbs : b.size = a.size + 1 := push_size a v l h
      have hext : Ext a b := ⟨by omega, fun i h2 hi => (hbv i).trans (push_var a v l h i h2 hi),
        fun i h2 hi => (hbl i).trans (push_lo hok v l h i h2 hi),
        fun i h2 hi => (hbh i).trans (push_hi hok v l h i h2 hi)⟩
      have hnew : b.var a.size = v ∧ b.lo a.size = l ∧ b.hi a.size = h :=
        ⟨push_var_new a v l h, push_lo_new hok v l h, push_hi_new hok v l h⟩
      have hokb : Ok b := {
        szl := by
          show (p.los).size = (p.vars).size
          simp [p, push_los, push_vars, hok.szl]
        szh := by
          show (p.his).size = (p.vars).size
          simp [p, push_his, push_vars, hok.szh]
        szc := by
          show p.cvs.size = p.cks.size
          rcases push_cache a v l h with ⟨h1, h2⟩ | ⟨_, h2⟩
          · rw [h1, h2]; exact hok.szc
          · exact h2
        child := by
          intro i h2 hi
          by_cases hia : i < a.size
          · rw [hext.lo_eq i h2 hia, hext.hi_eq i h2 hia]; exact hok.child i h2 hia
          · have : i = a.size := by omega
            subst this; rw [hnew.2.1, hnew.2.2]; exact ⟨hl, hh⟩
        uniqS := by
          intro k i hk
          have hk' : a.uniq[k]? = some i := by simpa [b, p, push_uniq] using hk
          obtain ⟨h2, hs, hpi, hpk⟩ := hok.uniqS k i hk'
          rw [hext.var_eq i h2 hs, hext.lo_eq i h2 hs, hext.hi_eq i h2 hs]
          exact ⟨h2, by omega, hpi, hpk⟩
        bigS := by
          intro t i hk
          simp only [b, p, push_uniqBig, Std.HashMap.getElem?_insert, beq_iff_eq] at hk
          split at hk
          · rename_i hkk
            cases hk; subst hkk
            rw [hnew.1, hnew.2.1, hnew.2.2]
            exact ⟨two_le_size a, by omega, rfl⟩
          · obtain ⟨h2, hs, ht⟩ := hok.bigS t i hk
            rw [hext.var_eq i h2 hs, hext.lo_eq i h2 hs, hext.hi_eq i h2 hs]
            exact ⟨h2, by omega, ht⟩
        uniqC := by
          intro i h2 hi
          by_cases hia : i < a.size
          · rw [hext.var_eq i h2 hia, hext.lo_eq i h2 hia, hext.hi_eq i h2 hia]
            obtain ⟨hc1, hc2⟩ := hok.uniqC i h2 hia
            constructor
            · intro hpi
              simpa [b, p, push_uniq] using hc1 hpi
            · intro hpi
              simp only [b, p, push_uniqBig, Std.HashMap.getElem?_insert, beq_iff_eq]
              split
              · rename_i hkk
                rw [hkk, hc2 hpi] at hnone; cases hnone
              · exact hc2 hpi
          · have : i = a.size := by omega
            subst this
            rw [hnew.1, hnew.2.1, hnew.2.2]
            constructor
            · intro hpt; rw [hpt] at hp; cases hp
            · intro _
              simp [b, p, push_uniqBig]
        cache := push_cache_ok hok v l h hext rfl rfl }
      show NodeSpec a v l h (a.size, b)
      refine ⟨hokb, hext, two_le_size a, by show a.size < b.size; omega, ?_⟩
      show b.toBdd a.size = _
      rw [toBdd_node hokb (two_le_size a) (by omega), hnew.1, hnew.2.1, hnew.2.2,
        hext.toBdd_eq _ hl, hext.toBdd_eq _ hh]

/-- What an operation promises: a consistent extension and an identifier
of tree `t`. -/
def OpSpec (a : Arena) (r : Nat × Arena) (t : Bdd) : Prop :=
  Ok r.2 ∧ Ext a r.2 ∧ r.1 < r.2.size ∧ r.2.toBdd r.1 = t

theorem OpSpec.mono {a b : Arena} {r : Nat × Arena} {t : Bdd} (he : Ext a b) (hr : OpSpec b r t) :
    Ext a r.2 := he.trans hr.2.1

theorem opSpec_self {a : Arena} (hok : Ok a) {i : Nat} (hi : i < a.size) :
    OpSpec a (i, a) (a.toBdd i) :=
  ⟨hok, Ext.refl a, hi, rfl⟩

theorem mkNode_spec {a : Arena} (hok : Ok a) (v l h : Nat) (hl : l < a.size) (hh : h < a.size) :
    OpSpec a (a.mkNode v l h) (Bdd.mk v (a.toBdd l) (a.toBdd h)) := by
  unfold mkNode
  split
  · rename_i he; subst he
    simp only [Bdd.mk, ↓reduceIte]
    exact opSpec_self hok hl
  · rename_i hne
    obtain ⟨hok', hext, _, hs, ht⟩ := node_spec hok v l h hl hh
    refine ⟨hok', hext, hs, ?_⟩
    have hne' : a.toBdd l ≠ a.toBdd h := fun he => hne ((toBdd_inj' hok hl hh).mp he)
    simp [ht, Bdd.mk, hne']

theorem ofBdd_spec {a : Arena} (hok : Ok a) : ∀ b : Bdd, OpSpec a (a.ofBdd b) b
  | .ff => by
      simp only [ofBdd]
      exact ⟨hok, Ext.refl a, show 0 < a.size by have := two_le_size a; omega, toBdd_zero a⟩
  | .tt => by
      simp only [ofBdd]
      exact ⟨hok, Ext.refl a, show 1 < a.size by have := two_le_size a; omega, toBdd_one a⟩
  | .node v lo hi => by
      simp only [ofBdd]
      obtain ⟨hok1, he1, hl1, ht1⟩ := ofBdd_spec hok lo
      obtain ⟨hok2, he2, hl2, ht2⟩ := ofBdd_spec hok1 hi
      obtain ⟨hok3, he3, _, hs3, ht3⟩ :=
        node_spec hok2 v (a.ofBdd lo).1 ((a.ofBdd lo).2.ofBdd hi).1
          (Nat.lt_of_lt_of_le hl1 he2.size_le) hl2
      refine ⟨hok3, he1.trans (he2.trans he3), hs3, ?_⟩
      rw [ht3, he2.toBdd_eq _ hl1, ht1, ht2]

/-- A computed result, remembered in the cache. -/
theorem remember_spec {a b : Arena} {op x y : Nat} (hop : op < 4)
    (hx : x < a.size) (hy : y < a.size) {r : Nat × Arena} {t : Bdd}
    (hr : OpSpec b r t) (hab : Ext a b) (ht : t = opSpec op (a.toBdd x) (a.toBdd y)) :
    OpSpec a (r.1, r.2.remember op x y r.1) t := by
  obtain ⟨hok', he, hs, hrt⟩ := hr
  have he' := hab.trans he
  have hsm := remember_same r.2 op x y r.1
  refine ⟨remember_ok hok' hop (Nat.lt_of_lt_of_le hx he'.size_le)
    (Nat.lt_of_lt_of_le hy he'.size_le) hs ?_, he'.trans hsm.ext, by rw [hsm.size_eq]; exact hs, ?_⟩
  · rw [hrt, he'.toBdd_eq _ hx, he'.toBdd_eq _ hy]; exact ht
  · rw [hsm.ext.toBdd_eq _ hs]; exact hrt

theorem not_spec : ∀ x (a : Arena), Ok a → x < a.size → OpSpec a (a.not x) (a.toBdd x).not := by
  intro x
  induction x using Nat.strongRecOn with
  | _ x ih =>
    intro a hok hx
    rw [Arena.not.eq_1]
    by_cases h0 : x = 0
    · subst h0; simp only [↓reduceIte, toBdd_zero, Bdd.not]
      exact ⟨hok, Ext.refl a, show 1 < a.size by have := two_le_size a; omega, toBdd_one a⟩
    by_cases h1 : x = 1
    · subst h1; simp only [↓reduceIte, toBdd_one, Bdd.not, Nat.one_ne_zero]
      exact ⟨hok, Ext.refl a, show 0 < a.size by have := two_le_size a; omega, toBdd_zero a⟩
    simp only [h0, h1, ↓reduceIte]
    split
    · rename_i z hz
      obtain ⟨_, _, hzs, hzt⟩ := cached_spec hok (by decide) hz
      exact ⟨hok, Ext.refl a, hzs, by rw [hzt]; rfl⟩
    · have hc := hok.child x (by omega) hx
      simp only [hc, and_self, ↓reduceDIte]
      have hr1 := ih _ hc.1 a hok (by omega)
      have hr2 := ih _ hc.2 _ hr1.1 (Nat.lt_of_lt_of_le (by omega) hr1.2.1.size_le)
      have hn := node_spec hr2.1 (a.var x) (a.not (a.lo x)).1 ((a.not (a.lo x)).2.not (a.hi x)).1
        (Nat.lt_of_lt_of_le hr1.2.2.1 hr2.2.1.size_le) hr2.2.2.1
      refine remember_spec (by decide) hx (show 0 < a.size by have := two_le_size a; omega)
        (t := (a.toBdd x).not) ⟨hn.1, hn.2.1, hn.2.2.2.1, ?_⟩ (hr1.2.1.trans hr2.2.1) ?_
      · rw [hn.2.2.2.2, hr2.2.2.2, hr2.2.1.toBdd_eq _ hr1.2.2.1, hr1.2.2.2,
          hr1.2.1.toBdd_eq _ (by omega), toBdd_node hok (by omega) hx]
        rfl
      · rfl

/-- Two computations, then a node of their results. -/
theorem two_mk {a : Arena} (v : Nat) {r1 : Nat × Arena} {t1 : Bdd} (h1 : OpSpec a r1 t1)
    {r2 : Nat × Arena} {t2 : Bdd} (h2 : OpSpec r1.2 r2 t2) :
    OpSpec a (r2.2.mkNode v r1.1 r2.1) (Bdd.mk v t1 t2) := by
  have hm := mkNode_spec h2.1 v r1.1 r2.1 (Nat.lt_of_lt_of_le h1.2.2.1 h2.2.1.size_le) h2.2.2.1
  refine ⟨hm.1, h1.2.1.trans (h2.2.1.trans hm.2.1), hm.2.2.1, ?_⟩
  rw [hm.2.2.2, h2.2.1.toBdd_eq _ h1.2.2.1, h1.2.2.2, h2.2.2.2]

theorem lt_of_ext {a b : Arena} (he : Ext a b) {i : Nat} (hi : i < a.size) : i < b.size :=
  Nat.lt_of_lt_of_le hi he.size_le

theorem Bdd_and_node (v v' : Nat) (lo hi lo' hi' : Bdd) :
    (Bdd.node v lo hi).and (.node v' lo' hi') =
      if v = v' then Bdd.mk v (lo.and lo') (hi.and hi')
      else if v < v' then Bdd.mk v (lo.and (.node v' lo' hi')) (hi.and (.node v' lo' hi'))
      else Bdd.mk v' ((Bdd.node v lo hi).and lo') ((Bdd.node v lo hi).and hi') := by
  simp only [Bdd.and]

theorem and_spec : ∀ n (a : Arena) x y, x + y < n → Ok a → x < a.size → y < a.size →
    OpSpec a (a.and x y) ((a.toBdd x).and (a.toBdd y)) := by
  intro n
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro a x y hn hok hx hy
    rw [Arena.and.eq_1]
    by_cases hx0 : x = 0
    · subst hx0; simp only [↓reduceIte, toBdd_zero]
      exact ⟨hok, Ext.refl a, show 0 < a.size by have := two_le_size a; omega,
        by rw [toBdd_zero]; simp [Bdd.and]⟩
    by_cases hy0 : y = 0
    · subst hy0; simp only [hx0, ↓reduceIte, toBdd_zero]
      refine ⟨hok, Ext.refl a, show 0 < a.size by have := two_le_size a; omega, ?_⟩
      rw [toBdd_zero]; cases a.toBdd x <;> simp [Bdd.and]
    by_cases hx1 : x = 1
    · subst hx1; simp only [hy0, ↓reduceIte, toBdd_one, Nat.one_ne_zero]
      refine ⟨hok, Ext.refl a, hy, ?_⟩
      cases a.toBdd y <;> simp [Bdd.and]
    by_cases hy1 : y = 1
    · subst hy1; simp only [hx0, hx1, ↓reduceIte, toBdd_one, Nat.one_ne_zero]
      refine ⟨hok, Ext.refl a, hx, ?_⟩
      cases a.toBdd x <;> simp [Bdd.and]
    simp only [hx0, hy0, hx1, hy1, ↓reduceIte]
    split
    · rename_i z hz
      obtain ⟨_, _, hzs, hzt⟩ := cached_spec hok (by decide) hz
      exact ⟨hok, Ext.refl a, hzs, hzt⟩
    · have hcx := hok.child x (by omega) hx
      have hcy := hok.child y (by omega) hy
      simp only [hcx, hcy, and_self, ↓reduceDIte]
      refine remember_spec (b := a) (by decide) hx hy ?_ (Ext.refl a) rfl
      rw [toBdd_node hok (by omega) hx, toBdd_node hok (by omega) hy, Bdd_and_node]
      by_cases hv : a.var x = a.var y
      · simp only [hv, ↓reduceIte]
        have h1 := ih a (a.lo x) (a.lo y) (by omega) hok (by omega) (by omega)
        have h2 := ih _ (a.hi x) (a.hi y) (by omega) h1.1
          (lt_of_ext h1.2.1 (by omega)) (lt_of_ext h1.2.1 (by omega))
        have := two_mk (a.var y) h1 h2
        rwa [h1.2.1.toBdd_eq _ (by omega), h1.2.1.toBdd_eq _ (by omega)] at this
      by_cases hlt : a.var x < a.var y
      · simp only [hv, hlt, ↓reduceIte]
        have h1 := ih a (a.lo x) y (by omega) hok (by omega) hy
        have h2 := ih _ (a.hi x) y (by omega) h1.1
          (lt_of_ext h1.2.1 (by omega)) (lt_of_ext h1.2.1 hy)
        have := two_mk (a.var x) h1 h2
        rwa [h1.2.1.toBdd_eq _ (by omega), h1.2.1.toBdd_eq _ hy,
          toBdd_node hok (by omega) hy] at this
      · simp only [hv, hlt, ↓reduceIte]
        have h1 := ih a x (a.lo y) (by omega) hok hx (by omega)
        have h2 := ih _ x (a.hi y) (by omega) h1.1
          (lt_of_ext h1.2.1 hx) (lt_of_ext h1.2.1 (by omega))
        have := two_mk (a.var y) h1 h2
        rwa [h1.2.1.toBdd_eq _ hx, h1.2.1.toBdd_eq _ (by omega),
          toBdd_node hok (by omega) hx] at this

theorem Bdd_or_node (v v' : Nat) (lo hi lo' hi' : Bdd) :
    (Bdd.node v lo hi).or (.node v' lo' hi') =
      if v = v' then Bdd.mk v (lo.or lo') (hi.or hi')
      else if v < v' then Bdd.mk v (lo.or (.node v' lo' hi')) (hi.or (.node v' lo' hi'))
      else Bdd.mk v' ((Bdd.node v lo hi).or lo') ((Bdd.node v lo hi).or hi') := by
  simp only [Bdd.or]

theorem or_spec : ∀ n (a : Arena) x y, x + y < n → Ok a → x < a.size → y < a.size →
    OpSpec a (a.or x y) ((a.toBdd x).or (a.toBdd y)) := by
  intro n
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro a x y hn hok hx hy
    rw [Arena.or.eq_1]
    by_cases hx1 : x = 1
    · subst hx1; simp only [↓reduceIte, toBdd_one]
      exact ⟨hok, Ext.refl a, show 1 < a.size by have := two_le_size a; omega,
        by rw [toBdd_one]; simp [Bdd.or]⟩
    by_cases hy1 : y = 1
    · subst hy1; simp only [hx1, ↓reduceIte, toBdd_one]
      refine ⟨hok, Ext.refl a, show 1 < a.size by have := two_le_size a; omega, ?_⟩
      rw [toBdd_one]; cases a.toBdd x <;> simp [Bdd.or]
    by_cases hx0 : x = 0
    · subst hx0; simp only [hy1, ↓reduceIte, toBdd_zero, Nat.zero_ne_one]
      refine ⟨hok, Ext.refl a, hy, ?_⟩
      cases a.toBdd y <;> simp [Bdd.or]
    by_cases hy0 : y = 0
    · subst hy0; simp only [hx0, hx1, ↓reduceIte, toBdd_zero, Nat.zero_ne_one]
      refine ⟨hok, Ext.refl a, hx, ?_⟩
      cases a.toBdd x <;> simp [Bdd.or]
    simp only [hx0, hy0, hx1, hy1, ↓reduceIte]
    split
    · rename_i z hz
      obtain ⟨_, _, hzs, hzt⟩ := cached_spec hok (by decide) hz
      exact ⟨hok, Ext.refl a, hzs, hzt⟩
    · have hcx := hok.child x (by omega) hx
      have hcy := hok.child y (by omega) hy
      simp only [hcx, hcy, and_self, ↓reduceDIte]
      refine remember_spec (b := a) (op := 1) (by decide) hx hy ?_ (Ext.refl a) rfl
      rw [toBdd_node hok (by omega) hx, toBdd_node hok (by omega) hy, Bdd_or_node]
      by_cases hv : a.var x = a.var y
      · simp only [hv, ↓reduceIte]
        have h1 := ih a (a.lo x) (a.lo y) (by omega) hok (by omega) (by omega)
        have h2 := ih _ (a.hi x) (a.hi y) (by omega) h1.1
          (lt_of_ext h1.2.1 (by omega)) (lt_of_ext h1.2.1 (by omega))
        have := two_mk (a.var y) h1 h2
        rwa [h1.2.1.toBdd_eq _ (by omega), h1.2.1.toBdd_eq _ (by omega)] at this
      by_cases hlt : a.var x < a.var y
      · simp only [hv, hlt, ↓reduceIte]
        have h1 := ih a (a.lo x) y (by omega) hok (by omega) hy
        have h2 := ih _ (a.hi x) y (by omega) h1.1
          (lt_of_ext h1.2.1 (by omega)) (lt_of_ext h1.2.1 hy)
        have := two_mk (a.var x) h1 h2
        rwa [h1.2.1.toBdd_eq _ (by omega), h1.2.1.toBdd_eq _ hy,
          toBdd_node hok (by omega) hy] at this
      · simp only [hv, hlt, ↓reduceIte]
        have h1 := ih a x (a.lo y) (by omega) hok hx (by omega)
        have h2 := ih _ x (a.hi y) (by omega) h1.1
          (lt_of_ext h1.2.1 hx) (lt_of_ext h1.2.1 (by omega))
        have := two_mk (a.var y) h1 h2
        rwa [h1.2.1.toBdd_eq _ hx, h1.2.1.toBdd_eq _ (by omega),
          toBdd_node hok (by omega) hx] at this

theorem Bdd_andNot_node (v v' : Nat) (lo hi lo' hi' : Bdd) :
    (Bdd.node v lo hi).andNot (.node v' lo' hi') =
      if v = v' then Bdd.mk v (lo.andNot lo') (hi.andNot hi')
      else if v < v' then Bdd.mk v (lo.andNot (.node v' lo' hi')) (hi.andNot (.node v' lo' hi'))
      else Bdd.mk v' ((Bdd.node v lo hi).andNot lo') ((Bdd.node v lo hi).andNot hi') := by
  simp only [Bdd.andNot]

theorem andNot_spec : ∀ n (a : Arena) x y, x + y < n → Ok a → x < a.size → y < a.size →
    OpSpec a (a.andNot x y) ((a.toBdd x).andNot (a.toBdd y)) := by
  intro n
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro a x y hn hok hx hy
    rw [Arena.andNot.eq_1]
    by_cases hx0 : x = 0
    · subst hx0; simp only [↓reduceIte, toBdd_zero]
      exact ⟨hok, Ext.refl a, show 0 < a.size by have := two_le_size a; omega,
        by rw [toBdd_zero]; simp [Bdd.andNot]⟩
    by_cases hy1 : y = 1
    · subst hy1; simp only [hx0, ↓reduceIte, toBdd_one]
      refine ⟨hok, Ext.refl a, show 0 < a.size by have := two_le_size a; omega, ?_⟩
      rw [toBdd_zero]; cases a.toBdd x <;> simp [Bdd.andNot]
    by_cases hy0 : y = 0
    · subst hy0; simp only [hx0, ↓reduceIte, toBdd_zero, Nat.zero_ne_one]
      refine ⟨hok, Ext.refl a, hx, ?_⟩
      cases a.toBdd x <;> simp [Bdd.andNot]
    by_cases hx1 : x = 1
    · subst hx1; simp only [hy0, hy1, ↓reduceIte, toBdd_one, Nat.one_ne_zero]
      have := not_spec y a hok hy
      have he : Bdd.tt.andNot (a.toBdd y) = (a.toBdd y).not := by
        have h0 := toBdd_ne_ff hok hy hy0
        have h1 : a.toBdd y ≠ .tt := fun h => hy1 ((toBdd_inj' hok hy (by
          have := two_le_size a; omega)).mp (h.trans (toBdd_one a).symm))
        cases hb : a.toBdd y <;> simp_all [Bdd.andNot]
      rw [he]; exact this
    simp only [hx0, hy0, hx1, hy1, ↓reduceIte]
    split
    · rename_i z hz
      obtain ⟨_, _, hzs, hzt⟩ := cached_spec hok (by decide) hz
      exact ⟨hok, Ext.refl a, hzs, hzt⟩
    · have hcx := hok.child x (by omega) hx
      have hcy := hok.child y (by omega) hy
      simp only [hcx, hcy, and_self, ↓reduceDIte]
      refine remember_spec (b := a) (op := 2) (by decide) hx hy ?_ (Ext.refl a) rfl
      rw [toBdd_node hok (by omega) hx, toBdd_node hok (by omega) hy, Bdd_andNot_node]
      by_cases hv : a.var x = a.var y
      · simp only [hv, ↓reduceIte]
        have h1 := ih a (a.lo x) (a.lo y) (by omega) hok (by omega) (by omega)
        have h2 := ih _ (a.hi x) (a.hi y) (by omega) h1.1
          (lt_of_ext h1.2.1 (by omega)) (lt_of_ext h1.2.1 (by omega))
        have := two_mk (a.var y) h1 h2
        rwa [h1.2.1.toBdd_eq _ (by omega), h1.2.1.toBdd_eq _ (by omega)] at this
      by_cases hlt : a.var x < a.var y
      · simp only [hv, hlt, ↓reduceIte]
        have h1 := ih a (a.lo x) y (by omega) hok (by omega) hy
        have h2 := ih _ (a.hi x) y (by omega) h1.1
          (lt_of_ext h1.2.1 (by omega)) (lt_of_ext h1.2.1 hy)
        have := two_mk (a.var x) h1 h2
        rwa [h1.2.1.toBdd_eq _ (by omega), h1.2.1.toBdd_eq _ hy,
          toBdd_node hok (by omega) hy] at this
      · simp only [hv, hlt, ↓reduceIte]
        have h1 := ih a x (a.lo y) (by omega) hok hx (by omega)
        have h2 := ih _ x (a.hi y) (by omega) h1.1
          (lt_of_ext h1.2.1 hx) (lt_of_ext h1.2.1 (by omega))
        have := two_mk (a.var y) h1 h2
        rwa [h1.2.1.toBdd_eq _ hx, h1.2.1.toBdd_eq _ (by omega),
          toBdd_node hok (by omega) hx] at this

/-! ## Summary -/

theorem empty_ok : Ok empty where
  szl := by simp [empty]
  szh := by simp [empty]
  szc := by simp [empty]
  child := by intro i h2 hi; simp [empty, size] at hi; omega
  uniqS := by intro k i hk; simp [empty] at hk
  bigS := by intro t i hk; simp [empty] at hk
  uniqC := by intro i h2 hi; simp [empty, size] at hi; omega
  cache := by
    intro j c hj
    exfalso
    simp only [empty, Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at hj
    split at hj <;> simp at hj

theorem and_spec' {a : Arena} (hok : Ok a) {x y : Nat} (hx : x < a.size) (hy : y < a.size) :
    OpSpec a (a.and x y) ((a.toBdd x).and (a.toBdd y)) :=
  and_spec (x + y + 1) a x y (by omega) hok hx hy

theorem or_spec' {a : Arena} (hok : Ok a) {x y : Nat} (hx : x < a.size) (hy : y < a.size) :
    OpSpec a (a.or x y) ((a.toBdd x).or (a.toBdd y)) :=
  or_spec (x + y + 1) a x y (by omega) hok hx hy

theorem andNot_spec' {a : Arena} (hok : Ok a) {x y : Nat} (hx : x < a.size) (hy : y < a.size) :
    OpSpec a (a.andNot x y) ((a.toBdd x).andNot (a.toBdd y)) :=
  andNot_spec (x + y + 1) a x y (by omega) hok hx hy

end Arena
end Ltl2tgba
