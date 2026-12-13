module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Mixed-status residual bound for the cyclic transfer matrix used by
`verify_windows` in `verify.py`. A cyclic binary word has the same number of
upward and downward transitions. There are at most `2 * m.choose (2 * j)`
words with `j` transitions of each type, each word has weight at most `e ^ j`
when every downward entry is at most `e` and every other entry is at most `1`,
and the mixed mass is at most `m ^ 2 * e / (1 - m ^ 2 * e)`. -/

@[expose] public section

open Finset

namespace DominationUnimodality

/-- The successor of a position on a cycle. -/
def cyclicSucc {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- On a nonempty cycle, `cyclicSucc` is addition by `1`. -/
theorem cyclicSucc_eq_add_one {m : ℕ} [NeZero m] (i : Fin m) :
    cyclicSucc i = i + 1 := by
  apply Fin.ext
  simp [cyclicSucc, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- Positions where a cyclic word goes from `false` to `true`. -/
def cyclicUpSet {m : ℕ} (w : Fin m → Bool) : Finset (Fin m) :=
  univ.filter fun i => w i = false ∧ w (cyclicSucc i) = true

/-- Positions where a cyclic word goes from `true` to `false`. -/
def cyclicDownSet {m : ℕ} (w : Fin m → Bool) : Finset (Fin m) :=
  univ.filter fun i => w i = true ∧ w (cyclicSucc i) = false

/-- Positions where a cyclic word changes value. -/
def cyclicTransitionSet {m : ℕ} (w : Fin m → Bool) : Finset (Fin m) :=
  univ.filter fun i => w i ≠ w (cyclicSucc i)

/-- The number of upward transitions of a cyclic word. -/
def cyclicUp {m : ℕ} (w : Fin m → Bool) : ℕ := (cyclicUpSet w).card

/-- The number of downward transitions of a cyclic word. -/
def cyclicDown {m : ℕ} (w : Fin m → Bool) : ℕ := (cyclicDownSet w).card

/-- A word is mixed when it is not constant. -/
def cyclicMixed {m : ℕ} (w : Fin m → Bool) : Prop := ∃ i j, w i ≠ w j

instance {m : ℕ} (w : Fin m → Bool) : Decidable (cyclicMixed w) :=
  Fintype.decidableExistsFintype

/-- The weight of a cyclic word under a two-state transition matrix. -/
noncomputable def cyclicWordWeight (M : Bool → Bool → ℝ) {m : ℕ} (w : Fin m → Bool) : ℝ :=
  ∏ i, M (w i) (w (cyclicSucc i))

private theorem bool_ne_iff {a b : Bool} :
    a ≠ b ↔ (a = false ∧ b = true) ∨ (a = true ∧ b = false) := by
  cases a <;> cases b <;> simp

theorem cyclicTransitionSet_eq_union {m : ℕ} (w : Fin m → Bool) :
    cyclicTransitionSet w = cyclicUpSet w ∪ cyclicDownSet w := by
  ext i
  simp only [cyclicTransitionSet, cyclicUpSet, cyclicDownSet, mem_filter, mem_univ,
    true_and, mem_union]
  exact bool_ne_iff

theorem cyclicDownSet_disjoint_cyclicUpSet {m : ℕ} (w : Fin m → Bool) :
    Disjoint (cyclicDownSet w) (cyclicUpSet w) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  simp only [cyclicDownSet, cyclicUpSet, mem_filter, mem_univ, true_and] at hi hj
  rw [hi.1] at hj
  exact absurd hj.1 (by decide)

theorem cyclicTransitionSet_card {m : ℕ} (w : Fin m → Bool) :
    (cyclicTransitionSet w).card = cyclicUp w + cyclicDown w := by
  rw [cyclicTransitionSet_eq_union,
    Finset.card_union_of_disjoint (cyclicDownSet_disjoint_cyclicUpSet w).symm]
  simp [cyclicUp, cyclicDown, Nat.add_comm]

/-- A word on a nonempty cycle is determined by its transition set and its
value at position `0`. -/
theorem eq_of_cyclicTransitionSet_eq_of_eq_zero {m : ℕ} [NeZero m]
    {w w' : Fin m → Bool} (hT : cyclicTransitionSet w = cyclicTransitionSet w')
    (h0 : w 0 = w' 0) : w = w' := by
  have claim : ∀ k (hk : k < m), w ⟨k, hk⟩ = w' ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
        intro hk
        have hz : (⟨0, hk⟩ : Fin m) = 0 := by
          apply Fin.ext
          simp
        rw [hz]
        exact h0
    | succ k ih =>
        intro hk
        have hk' : k < m := by omega
        have ih' : w ⟨k, hk'⟩ = w' ⟨k, hk'⟩ := ih hk'
        set i : Fin m := ⟨k, hk'⟩ with hi
        have hi1 : cyclicSucc i = ⟨k + 1, hk⟩ := by
          apply Fin.ext
          simp [cyclicSucc, hi, Nat.mod_eq_of_lt hk]
        have hmem : (w i ≠ w (cyclicSucc i)) ↔ w' i ≠ w' (cyclicSucc i) := by
          have h := congrArg (i ∈ ·) hT
          simpa [cyclicTransitionSet] using h
        rw [hi1] at hmem
        cases hwi : w i <;> cases hw'i : w' i <;>
          cases hwn : w ⟨k + 1, hk⟩ <;> cases hw'n : w' ⟨k + 1, hk⟩ <;>
          simp_all
  funext i
  exact claim i.val i.isLt

/-- Upward and downward transition counts agree on a cycle. The indicator of
`true` telescopes to zero around the cycle. -/
theorem cyclicUp_eq_cyclicDown {m : ℕ} (w : Fin m → Bool) :
    cyclicUp w = cyclicDown w := by
  classical
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp [cyclicUp, cyclicDown, cyclicUpSet, cyclicDownSet]
  haveI : NeZero m := ⟨by omega⟩
  let v : Fin m → ℤ := fun i => if w i then 1 else 0
  have hshift : ∑ i, v (cyclicSucc i) = ∑ i, v i := by
    have h := Fintype.sum_bijective (finRotate m) (Equiv.bijective _)
      (fun i => v (finRotate m i)) v (fun i => rfl)
    have h2 : (∑ i, v (finRotate m i)) = ∑ i, v (cyclicSucc i) :=
      Finset.sum_congr rfl fun i _ =>
        (congrArg v (finRotate_apply i)).trans
          (congrArg v (cyclicSucc_eq_add_one i).symm)
    rw [h2] at h
    exact h
  have hterm : ∀ i : Fin m, v (cyclicSucc i) - v i =
      (if w i = false ∧ w (cyclicSucc i) = true then (1 : ℤ) else 0) -
        (if w i = true ∧ w (cyclicSucc i) = false then (1 : ℤ) else 0) := by
    intro i
    cases h1 : w i <;> cases h2 : w (cyclicSucc i) <;> simp [v, h1, h2]
  have hsum : ∑ i, (v (cyclicSucc i) - v i) = 0 := by
    rw [Finset.sum_sub_distrib, hshift, sub_self]
  have hcount : (∑ i, (v (cyclicSucc i) - v i)) =
      (cyclicUp w : ℤ) - (cyclicDown w : ℤ) := by
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib]
    simp [cyclicUp, cyclicDown, cyclicUpSet, cyclicDownSet]
  rw [hcount] at hsum
  have hcast : (cyclicUp w : ℤ) = (cyclicDown w : ℤ) := by linarith
  exact_mod_cast hcast

/-- A mixed word has at least one downward transition. -/
theorem one_le_cyclicDown_of_cyclicMixed {m : ℕ} {w : Fin m → Bool}
    (hw : cyclicMixed w) : 1 ≤ cyclicDown w := by
  classical
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    obtain ⟨i, _, _⟩ := hw
    have := i.isLt
    omega
  haveI : NeZero m := ⟨by omega⟩
  by_contra hlt
  push_neg at hlt
  have hd : cyclicDown w = 0 := by omega
  have hu : cyclicUp w = 0 := by rw [cyclicUp_eq_cyclicDown]; exact hd
  have hT : cyclicTransitionSet w = ∅ := by
    rw [← Finset.card_eq_zero, cyclicTransitionSet_card, hu, hd]
  obtain ⟨i, j, hne⟩ := hw
  have hconst : cyclicTransitionSet (fun _ : Fin m => w 0) = ∅ := by
    simp [cyclicTransitionSet]
  have heq := eq_of_cyclicTransitionSet_eq_of_eq_zero (w := w)
    (w' := fun _ : Fin m => w 0) (by rw [hT, hconst]) rfl
  apply hne
  rw [heq]

/-- On a nonempty cycle, words with `j` transitions of each type inject into
pairs consisting of a `2 * j`-element transition set and a starting value. -/
theorem card_cyclicWords_up_down_le_of_neZero {m : ℕ} [NeZero m] (j : ℕ) :
    (univ.filter fun w : Fin m → Bool => cyclicUp w = j ∧ cyclicDown w = j).card ≤
      2 * m.choose (2 * j) := by
  classical
  let f : (Fin m → Bool) → Finset (Fin m) × Bool :=
    fun w => (cyclicTransitionSet w, w 0)
  let t : Finset (Finset (Fin m) × Bool) := univ.powersetCard (2 * j) ×ˢ univ
  have hmaps : Set.MapsTo f
      ↑(univ.filter fun w : Fin m → Bool => cyclicUp w = j ∧ cyclicDown w = j) ↑t := by
    intro w hw
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hw
    obtain ⟨hu, hd⟩ := hw
    refine Finset.mem_product.mpr ⟨?_, mem_univ _⟩
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [cyclicTransitionSet_card, hu, hd]
    ring
  have hinj : Set.InjOn f
      ↑(univ.filter fun w : Fin m → Bool => cyclicUp w = j ∧ cyclicDown w = j) := by
    intro w _ w' _ h
    simp only [f, Prod.mk.injEq] at h
    exact eq_of_cyclicTransitionSet_eq_of_eq_zero h.1 h.2
  calc
    (univ.filter fun w : Fin m → Bool => cyclicUp w = j ∧ cyclicDown w = j).card
        ≤ t.card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = m.choose (2 * j) * 2 := by
        simp [t, Finset.card_product]
    _ = 2 * m.choose (2 * j) := by ring

/-- Words with `j` transitions of each type number at most
`2 * m.choose (2 * j)`, also when `m = 0`. -/
theorem card_cyclicWords_up_down_le (m j : ℕ) :
    (univ.filter fun w : Fin m → Bool => cyclicUp w = j ∧ cyclicDown w = j).card ≤
      2 * m.choose (2 * j) := by
  classical
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    cases j with
    | zero =>
        calc
          (univ.filter fun w : Fin 0 → Bool => cyclicUp w = 0 ∧ cyclicDown w = 0).card
              ≤ (univ : Finset (Fin 0 → Bool)).card := Finset.card_filter_le _ _
          _ = 1 := by simp
          _ ≤ 2 * Nat.choose 0 0 := by norm_num
    | succ j =>
        have hempty : (univ.filter fun w : Fin 0 → Bool =>
            cyclicUp w = j + 1 ∧ cyclicDown w = j + 1) = ∅ := by
          ext w
          simp [cyclicUp, cyclicDown, cyclicUpSet, cyclicDownSet]
        rw [hempty]
        simp
  haveI : NeZero m := ⟨by omega⟩
  exact card_cyclicWords_up_down_le_of_neZero j

/-- For `j ≥ 1`, the count bound `2 * m.choose (2 * j)` is at most
`(m ^ 2) ^ j`, since `(2 * j)! ≥ 2`. -/
theorem two_mul_choose_two_mul_le_pow {m j : ℕ} (hj : 1 ≤ j) {e : ℝ} (he : 0 ≤ e) :
    2 * (m.choose (2 * j) : ℝ) * e ^ j ≤ ((m : ℝ) ^ 2 * e) ^ j := by
  have hchoose := Nat.choose_le_pow_div (α := ℝ) (2 * j) m
  have hfactNat : Nat.factorial 2 ≤ Nat.factorial (2 * j) :=
    Nat.factorial_le (by omega)
  have hfact : (2 : ℝ) ≤ ((2 * j).factorial : ℝ) := by
    have h2 : Nat.factorial 2 = 2 := by norm_num [Nat.factorial]
    rw [h2] at hfactNat
    exact_mod_cast hfactNat
  have hfactpos : (0 : ℝ) < ((2 * j).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  calc
    2 * (m.choose (2 * j) : ℝ) * e ^ j
        ≤ 2 * ((m : ℝ) ^ (2 * j) / ((2 * j).factorial : ℝ)) * e ^ j := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg he j)
          exact mul_le_mul_of_nonneg_left hchoose (by norm_num)
    _ = (2 / ((2 * j).factorial : ℝ)) * ((m : ℝ) ^ 2 * e) ^ j := by
          rw [mul_pow, ← pow_mul]
          field_simp
    _ ≤ 1 * ((m : ℝ) ^ 2 * e) ^ j := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (mul_nonneg (by positivity) he) j)
          exact div_le_one_of_le₀ hfact hfactpos.le
    _ = ((m : ℝ) ^ 2 * e) ^ j := one_mul _

/-- A finite geometric sum starting at the first power is bounded by
`r / (1 - r)`. -/
theorem sum_range_pow_succ_le_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑ j ∈ range N, r ^ (j + 1)) ≤ r / (1 - r) := by
  have hne : r ≠ 1 := ne_of_lt hr1
  have hpos : (0 : ℝ) < 1 - r := by linarith
  calc
    (∑ j ∈ range N, r ^ (j + 1))
        = r * ∑ j ∈ range N, r ^ j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => pow_succ' r j
    _ = r * (1 - r ^ N) / (1 - r) := by
          rw [geom_sum_eq hne N]
          field_simp
          ring_nf
    _ ≤ r / (1 - r) := by
          have hnum : r * (1 - r ^ N) ≤ r * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ hr0
            have := pow_nonneg hr0 N
            linarith
          have h := div_le_div_of_nonneg_right hnum hpos.le
          simpa using h

/-- Per-word bound from entry bounds: downward entries cost at most `e` and
all other entries cost at most `1`, so a word costs at most `e` to the number
of downward transitions. -/
theorem cyclicWordWeight_le_pow_of_entry_le {e : ℝ} (he : 0 ≤ e)
    (M : Bool → Bool → ℝ) (hMnn : ∀ a b, 0 ≤ M a b)
    (hM : ∀ a b, M a b ≤ if a = true ∧ b = false then e else 1)
    {m : ℕ} (w : Fin m → Bool) :
    cyclicWordWeight M w ≤ e ^ (cyclicDown w) := by
  classical
  have hprod : cyclicWordWeight M w ≤
      ∏ i, (if w i = true ∧ w (cyclicSucc i) = false then e else 1) := by
    unfold cyclicWordWeight
    exact Finset.prod_le_prod₀ (fun i _ => hMnn _ _) (fun i _ => hM _ _)
  have hcost : (∏ i, (if w i = true ∧ w (cyclicSucc i) = false then e else 1)) =
      e ^ (cyclicDown w) := by
    have hrewrite : (∏ i, (if w i = true ∧ w (cyclicSucc i) = false then e else 1)) =
        ∏ i, (if i ∈ cyclicDownSet w then e else 1) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h : w i = true ∧ w (cyclicSucc i) = false
      · have hmem : i ∈ cyclicDownSet w := by simp [cyclicDownSet, h]
        rw [if_pos h, if_pos hmem]
      · have hmem : i ∉ cyclicDownSet w := by
          simp only [cyclicDownSet, mem_filter, mem_univ, true_and]
          exact h
        rw [if_neg h, if_neg hmem]
    rw [hrewrite, Fintype.prod_ite_mem, Finset.prod_const]
    rfl
  exact hprod.trans_eq hcost

/-- The normalized transition entries from `REPORT.md`: at `x = 1`, divide the
transfer matrix by `F * B` and then by `max 1 v`, where `e = (1 - 2 ^ -b) ^ q`
and `v = 2 ^ p * e`. The matrix is `[[v - e, v - e], [e, 1]] / max 1 v`. -/
noncomputable def cyclicNormalizedEntry (e v : ℝ) : Bool → Bool → ℝ := fun a b =>
  if a = false then (v - e) / max 1 v
  else if b = false then e / max 1 v
  else 1 / max 1 v

/-- Per-word bound for the normalized entries: every nondownward entry is at
most `1` and the downward entry `e / max 1 v` is at most `e`. -/
theorem cyclicNormalizedEntry_nonneg {e v : ℝ} (he : 0 ≤ e) (hve : e ≤ v) :
    ∀ a b, 0 ≤ cyclicNormalizedEntry e v a b := by
  have hK : (0 : ℝ) ≤ max 1 v := le_trans zero_le_one (le_max_left 1 v)
  intro a b
  cases a <;> cases b <;>
    simp [cyclicNormalizedEntry, div_nonneg (sub_nonneg.mpr hve) hK,
      div_nonneg he hK, div_nonneg zero_le_one hK]

/-- Per-word bound for the normalized entries, with the entry bounds needed
for `cyclicWordWeight_le_pow_of_entry_le`. -/
theorem cyclicNormalizedEntry_le {e v : ℝ} (he : 0 ≤ e) (hve : e ≤ v) :
    ∀ a b, cyclicNormalizedEntry e v a b ≤
      if a = true ∧ b = false then e else 1 := by
  have hKpos : (0 : ℝ) < max 1 v := lt_of_lt_of_le zero_lt_one (le_max_left 1 v)
  have hK1 : (1 : ℝ) ≤ max 1 v := le_max_left 1 v
  intro a b
  cases a <;> cases b
  · simp only [cyclicNormalizedEntry, Bool.false_eq_true, if_true, if_false,
      and_false, not_false_eq_true, if_false]
    refine div_le_one_of_le₀ ?_ hKpos.le
    calc v - e ≤ v := by linarith
    _ ≤ max 1 v := le_max_right 1 v
  · simp only [cyclicNormalizedEntry, Bool.false_eq_true, if_true, if_false,
      and_false, not_false_eq_true, if_false]
    refine div_le_one_of_le₀ ?_ hKpos.le
    calc v - e ≤ v := by linarith
    _ ≤ max 1 v := le_max_right 1 v
  · simp only [cyclicNormalizedEntry, Bool.false_eq_true, if_false, Bool.true_eq_false,
      if_true, true_and, if_true]
    calc e / max 1 v ≤ e / 1 :=
          div_le_div_of_nonneg_left he zero_lt_one hK1
    _ = e := div_one e
  · simp only [cyclicNormalizedEntry, Bool.false_eq_true, if_false, Bool.true_eq_false,
      if_false, and_false, not_false_eq_true, if_false]
    exact div_le_one_of_le₀ hK1 hKpos.le

/-- A word under the normalized cyclic transfer entries has weight at most
`e` to its number of downward transitions. -/
theorem cyclicWordWeight_normalized_le {e v : ℝ} (he : 0 ≤ e) (hve : e ≤ v)
    {m : ℕ} (w : Fin m → Bool) :
    cyclicWordWeight (cyclicNormalizedEntry e v) w ≤ e ^ (cyclicDown w) :=
  cyclicWordWeight_le_pow_of_entry_le he _ (cyclicNormalizedEntry_nonneg he hve)
    (cyclicNormalizedEntry_le he hve) w

/-- The normalized bound at the concrete parameters of `verify_windows`:
`e = (1 - 2 ^ -b) ^ q` and `v = 2 ^ p * e`. -/
theorem cyclicWordWeight_normalized_pow_le {p q b : ℕ} {m : ℕ} (w : Fin m → Bool) :
    cyclicWordWeight (cyclicNormalizedEntry ((1 - 1 / 2 ^ b) ^ q)
      ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) w ≤
      ((1 - 1 / 2 ^ b) ^ q) ^ (cyclicDown w) := by
  set e : ℝ := (1 - 1 / 2 ^ b) ^ q with he_def
  have hbase : (0 : ℝ) ≤ 1 - 1 / 2 ^ b := by
    have hpow : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
    have hdiv : (1 : ℝ) / 2 ^ b ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < 2 ^ b)]
      exact hpow
    linarith
  have he : 0 ≤ e := pow_nonneg hbase q
  have hve : e ≤ (2 : ℝ) ^ p * e := by
    have h2p : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    calc e = 1 * e := (one_mul e).symm
    _ ≤ 2 ^ p * e := mul_le_mul_of_nonneg_right h2p he
  exact cyclicWordWeight_normalized_le he hve w

/-- Mixed-status mass bound: sum the per-word bound over words grouped by
their number `j ≥ 1` of downward transitions. At most `2 * m.choose (2 * j)`
words occur at each level, so the total is at most
`m ^ 2 * e / (1 - m ^ 2 * e)` when `m ^ 2 * e < 1`. -/
theorem sum_cyclicWordWeight_mixed_le {m : ℕ} {e : ℝ} (he : 0 ≤ e)
    (hmixed : (m : ℝ) ^ 2 * e < 1) (M : Bool → Bool → ℝ)
    (hMnn : ∀ a b, 0 ≤ M a b)
    (hM : ∀ a b, M a b ≤ if a = true ∧ b = false then e else 1) :
    (∑ w ∈ univ.filter (fun w : Fin m → Bool => cyclicMixed w), cyclicWordWeight M w) ≤
      (m : ℝ) ^ 2 * e / (1 - (m : ℝ) ^ 2 * e) := by
  classical
  set r : ℝ := (m : ℝ) ^ 2 * e with hr_def
  have hr0 : 0 ≤ r := mul_nonneg (by positivity) he
  have hmaps : ∀ w ∈ univ.filter (fun w : Fin m → Bool => cyclicMixed w), cyclicDown w ∈ Ico 1 (m + 1) := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    rw [Finset.mem_Ico]
    have hdown_le : cyclicDown w ≤ m := by
      calc cyclicDown w ≤ (univ : Finset (Fin m)).card := Finset.card_filter_le _ _
      _ = m := by simp
    exact ⟨one_le_cyclicDown_of_cyclicMixed hw, by omega⟩
  have hfiber : ∀ j ∈ Ico 1 (m + 1),
      (∑ w ∈ (univ.filter (fun w : Fin m → Bool => cyclicMixed w)).filter (fun w => cyclicDown w = j),
        cyclicWordWeight M w) ≤ r ^ j := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hcard : ((univ.filter (fun w : Fin m → Bool => cyclicMixed w)).filter
        (fun w => cyclicDown w = j)).card ≤ 2 * m.choose (2 * j) := by
      refine le_trans (Finset.card_le_card ?_) (card_cyclicWords_up_down_le m j)
      intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      obtain ⟨_, hdown⟩ := hw
      exact ⟨by rw [cyclicUp_eq_cyclicDown]; exact hdown, hdown⟩
    calc
      (∑ w ∈ (univ.filter (fun w : Fin m → Bool => cyclicMixed w)).filter (fun w => cyclicDown w = j),
          cyclicWordWeight M w)
          ≤ ((univ.filter (fun w : Fin m → Bool => cyclicMixed w)).filter
              (fun w => cyclicDown w = j)).card • e ^ j := by
            refine Finset.sum_le_card_nsmul _ _ _ fun w hw => ?_
            simp only [mem_filter, mem_univ, true_and] at hw
            rw [← hw.2]
            exact cyclicWordWeight_le_pow_of_entry_le he M hMnn hM w
      _ = (((univ.filter (fun w : Fin m → Bool => cyclicMixed w)).filter
            (fun w => cyclicDown w = j)).card : ℝ) * e ^ j := by
            rw [nsmul_eq_mul]
      _ ≤ (2 * (m.choose (2 * j) : ℝ)) * e ^ j := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg he j)
            have hcast : (((univ.filter (fun w : Fin m → Bool => cyclicMixed w)).filter
                (fun w => cyclicDown w = j)).card : ℝ) ≤
                ((2 * m.choose (2 * j) : ℕ) : ℝ) := by exact_mod_cast hcard
            push_cast at hcast
            exact hcast
      _ = 2 * (m.choose (2 * j) : ℝ) * e ^ j := by ring
      _ ≤ r ^ j := two_mul_choose_two_mul_le_pow hj.1 he
  calc
    (∑ w ∈ univ.filter (fun w : Fin m → Bool => cyclicMixed w), cyclicWordWeight M w)
        = ∑ j ∈ Ico 1 (m + 1),
            ∑ w ∈ (univ.filter (fun w : Fin m → Bool => cyclicMixed w)).filter (fun w => cyclicDown w = j),
              cyclicWordWeight M w :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ j ∈ Ico 1 (m + 1), r ^ j := Finset.sum_le_sum hfiber
    _ = ∑ j ∈ range m, r ^ (j + 1) := by
          rw [Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Nat.add_comm j 1]
    _ ≤ r / (1 - r) := sum_range_pow_succ_le_div hr0 hmixed m
    _ = (m : ℝ) ^ 2 * e / (1 - (m : ℝ) ^ 2 * e) := rfl

/-- Mixed-status mass bound for the normalized entries at the concrete
parameters of `verify_windows`, with `e = (1 - 2 ^ -b) ^ q`. -/
theorem sum_cyclicWordWeight_normalized_pow_mixed_le {p q b m : ℕ}
    (hmixed : (m : ℝ) ^ 2 * (1 - 1 / 2 ^ b) ^ q < 1) :
    (∑ w ∈ univ.filter (fun w : Fin m → Bool => cyclicMixed w),
        cyclicWordWeight (cyclicNormalizedEntry ((1 - 1 / 2 ^ b) ^ q)
          ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) w) ≤
      (m : ℝ) ^ 2 * (1 - 1 / 2 ^ b) ^ q /
        (1 - (m : ℝ) ^ 2 * (1 - 1 / 2 ^ b) ^ q) := by
  have hbase : (0 : ℝ) ≤ 1 - 1 / 2 ^ b := by
    have hpow : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
    have hdiv : (1 : ℝ) / 2 ^ b ≤ 1 := div_le_one_of_le₀ hpow (by positivity)
    linarith
  have he : (0 : ℝ) ≤ (1 - 1 / 2 ^ b) ^ q := pow_nonneg hbase q
  have hve : (1 - 1 / 2 ^ b) ^ q ≤
      (2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q := by
    have h2p : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    calc (1 - 1 / 2 ^ b) ^ q = 1 * (1 - 1 / 2 ^ b) ^ q := (one_mul _).symm
    _ ≤ 2 ^ p * (1 - 1 / 2 ^ b) ^ q := mul_le_mul_of_nonneg_right h2p he
  exact sum_cyclicWordWeight_mixed_le he hmixed _
    (cyclicNormalizedEntry_nonneg he hve) (cyclicNormalizedEntry_le he hve)

end DominationUnimodality
