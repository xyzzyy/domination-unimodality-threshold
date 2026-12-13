module

public import DominationUnimodality.ProductThinning
public import DominationUnimodality.HittingSets
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Bounds for the essential-element and obstructing-pair moments in product sampling. -/

@[expose] public section

open Finset Polynomial

namespace DominationUnimodality

variable {α : Type*} [DecidableEq α]

private lemma card_le_of_images {t u : Finset (Finset α)}
    (enc : Finset α → Finset α)
    (witness : ∀ d ∈ u, ∃ e ∈ t, enc e = d) :
    u.card ≤ t.card :=
  (card_le_card (s := u) (t := t.image enc) (fun d hd => mem_image.mpr (witness d hd))).trans
    card_image_le

/-- If deletion makes a selection invalid, some tested set is hit only by deleted elements. -/
theorem deletion_witness {family : Finset (Finset α)} {s d : Finset α}
    (invalid : ¬ hits family (s \ d)) :
    ∃ e ∈ family, s ∩ e ⊆ d := by
  obtain ⟨e, he, missed⟩ := not_hits_iff.mp invalid
  refine ⟨e, he, ?_⟩
  intro x hx
  by_contra absent
  exact (disjoint_left.mp missed (mem_sdiff.mpr ⟨(mem_inter.mp hx).1, absent⟩))
    (mem_inter.mp hx).2

/-- Each essential element of a valid hitting set has a singleton witness. -/
theorem essential_has_witness {family : Finset (Finset α)} {s : Finset α} {x : α}
    (valid : hits family s) (hx : x ∈ essential (hits family) s) :
    ∃ e ∈ family, s ∩ e = {x} := by
  have invalid : ¬ hits family (s \ {x}) := by
    simpa [sdiff_singleton_eq_erase] using (mem_filter.mp hx).2
  obtain ⟨e, he, subset⟩ := deletion_witness invalid
  obtain ⟨y, hy⟩ := not_disjoint_iff_nonempty_inter.mp (valid e he)
  have hyx := mem_singleton.mp (subset hy)
  exact ⟨e, he, Subset.antisymm subset (singleton_subset_iff.mpr (hyx ▸ hy))⟩

/-- A witness with one selected element uniquely identifies the essential element. -/
theorem essential_card_le_witnesses (family : Finset (Finset α)) (s : Finset α)
    (valid : hits family s) :
    (essential (hits family) s).card ≤ (family.filter fun e => (s ∩ e).card ≤ 1).card := by
  let singletons := (essential (hits family) s).image (fun x => ({x} : Finset α))
  have count : singletons.card = (essential (hits family) s).card := by
    exact card_image_of_injective _ singleton_injective
  rw [← count]
  apply card_le_of_images (fun e => s ∩ e)
  intro d hd
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
  obtain ⟨e, he, exactHit⟩ := essential_has_witness valid hx
  exact ⟨e, mem_filter.mpr ⟨he, by rw [exactHit, card_singleton]⟩, exactHit⟩

/-- A witness with two selected elements uniquely identifies the obstructing pair. -/
theorem obstructingPairs_card_le_witnesses (family : Finset (Finset α)) (s : Finset α) :
    (obstructingPairs (hits family) s).card ≤
      (family.filter fun e => (s ∩ e).card ≤ 2).card := by
  apply card_le_of_images (fun e => s ∩ e)
  intro d hd
  obtain ⟨pair, invalid⟩ := mem_filter.mp hd
  obtain ⟨removableSubset, cardinality⟩ := mem_powersetCard.mp pair
  obtain ⟨e, he, subset⟩ := deletion_witness invalid
  have opposite : d ⊆ s ∩ e := by
    intro x hx
    by_contra absent
    have leftCard : (d.erase x).card = 1 := by
      have := card_erase_add_one hx
      omega
    obtain ⟨y, hy⟩ := card_eq_one.mp leftCard
    have yMem : y ∈ d := (mem_erase.mp (show y ∈ d.erase x by rw [hy]; simp)).2
    have validAfter := (mem_filter.mp (removableSubset yMem)).2
    obtain ⟨z, hzIn, hzHit⟩ := not_disjoint_iff.mp (validAfter e he)
    have zHit := mem_inter.mpr ⟨(mem_erase.mp hzIn).2, hzHit⟩
    have zIn : z ∈ d.erase x :=
      mem_erase.mpr ⟨fun eq => absent (eq ▸ zHit), subset zHit⟩
    rw [hy] at zIn
    exact (mem_erase.mp hzIn).1 (mem_singleton.mp zIn)
  have exactHit := Subset.antisymm subset opposite
  exact ⟨e, mem_filter.mpr ⟨he, by rw [exactHit, cardinality]⟩, exactHit⟩

variable [Fintype α]

/-- The sum of the values of `f` with the unconditional weights of valid sets. -/
noncomputable def weightedMoment (Valid : Finset α → Prop) [DecidablePred Valid]
    (p : ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ s ∈ univ with Valid s, bernoulliWeight p s * f s

private lemma witness_sum (Valid : Finset α → Prop) [DecidablePred Valid] (p : ℝ)
    (family : Finset (Finset α)) (r : ℕ) :
    weightedMoment Valid p (fun s => (family.filter fun e => (s ∩ e).card ≤ r).card) =
      ∑ e ∈ family, bernoulliMass p (fun s => Valid s ∧ (s ∩ e).card ≤ r) := by
  have cardIndicator (s : Finset α) :
      ((family.filter fun e => (s ∩ e).card ≤ r).card : ℝ) =
        ∑ e ∈ family, if (s ∩ e).card ≤ r then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  simp only [weightedMoment, cardIndicator, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp only [bernoulliMass, sum_filter]
  apply sum_congr rfl
  intro s _
  by_cases hv : Valid s <;> by_cases hr : (s ∩ e).card ≤ r <;> simp [hv, hr]

/-- Bound a nonnegative count by the number of distinct witnesses and apply Harris
to each decreasing witness event. -/
theorem weightedMoment_le_witness_sum (Valid : Finset α → Prop) [DecidablePred Valid]
    (upward : Monotone Valid) (f : Finset α → ℕ) (family : Finset (Finset α)) (r : ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (count : ∀ s, Valid s → f s ≤ (family.filter fun e => (s ∩ e).card ≤ r).card) :
    weightedMoment Valid p (fun s => f s) ≤
      bernoulliMass p Valid * ∑ e ∈ family, bernoulliMass p (fun s => (s ∩ e).card ≤ r) := by
  calc
    _ ≤ weightedMoment Valid p (fun s => (family.filter fun e => (s ∩ e).card ≤ r).card) := by
      apply sum_le_sum
      intro s hs
      have bound : (f s : ℝ) ≤ ((family.filter fun e => (s ∩ e).card ≤ r).card : ℝ) :=
        by exact_mod_cast count s (mem_filter.mp hs).2
      exact mul_le_mul_of_nonneg_left bound (bernoulliWeight_nonneg hp hp₁ s)
    _ = _ := witness_sum Valid p family r
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro e _
      apply harris_opposite hp hp₁ Valid (fun s => (s ∩ e).card ≤ r) upward
      intro s t subset ht
      exact (card_le_card (fun _ hx => mem_inter.mpr
        ⟨subset (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩)).trans ht

private def relativeWeight (p : ℝ) (e s : Finset α) : ℝ :=
  p ^ s.card * (1 - p) ^ (e.card - s.card)

private lemma bernoulliWeight_split (p : ℝ) (e s : Finset α) :
    bernoulliWeight p s =
      relativeWeight p e (s ∩ e) * relativeWeight p (univ \ e) (s \ e) := by
  have hit := card_inter_add_card_sdiff s e
  have total := card_sdiff_add_card_eq_card (subset_univ e)
  rw [card_univ] at total
  have h₁ := card_le_card (inter_subset_right (s₁ := s) (s₂ := e))
  have h₂ := card_le_card (sdiff_subset_sdiff (subset_univ s) (Subset.rfl (s := e)))
  have notHit : (e.card - (s ∩ e).card) + ((univ \ e).card - (s \ e).card) =
      Fintype.card α - s.card := by omega
  unfold bernoulliWeight relativeWeight
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add, hit, notHit]

private lemma bernoulliMass_card_inter_le_restrict (p : ℝ) (e : Finset α) (r : ℕ) :
    bernoulliMass p (fun s => (s ∩ e).card ≤ r) =
      ∑ t ∈ e.powerset with t.card ≤ r, relativeWeight p e t := by
  let remainder := (univ : Finset α) \ e
  let pairWeight (t u : Finset α) :=
    if t.card ≤ r then relativeWeight p e t * relativeWeight p remainder u else 0
  have split :
      bernoulliMass p (fun s => (s ∩ e).card ≤ r) =
        ∑ t ∈ e.powerset, ∑ u ∈ remainder.powerset, pairWeight t u := by
    rw [bernoulliMass, sum_sigma']
    refine sum_nbij' (fun s => ⟨s ∩ e, s \ e⟩) (fun pair => pair.1 ∪ pair.2)
      ?_ ?_ ?_ ?_ ?_
    · intro s _
      exact mem_sigma.mpr ⟨mem_powerset.mpr inter_subset_right,
        mem_powerset.mpr (sdiff_subset_sdiff (subset_univ s) Subset.rfl)⟩
    · intro pair _
      exact mem_univ _
    · intro s _
      rw [union_comm, sdiff_union_inter]
    · rintro ⟨t, u⟩ h
      have ht := mem_powerset.mp (mem_sigma.mp h).1
      have hu := mem_powerset.mp (mem_sigma.mp h).2
      have unionInter : (t ∪ u) ∩ e = t := by
        ext x
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hx | hx, he⟩
          · exact hx
          · exact ((mem_sdiff.mp (hu hx)).2 he).elim
        · intro hx
          exact ⟨Or.inl hx, ht hx⟩
      have unionDiff : (t ∪ u) \ e = u := by
        ext x
        simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨hx | hx, he⟩
          · exact (he (ht hx)).elim
          · exact hx
        · intro hx
          exact ⟨Or.inr hx, (mem_sdiff.mp (hu hx)).2⟩
      simp only [unionInter, unionDiff]
    · intro s _
      simp only [pairWeight, remainder, bernoulliWeight_split p e s]
  rw [split, sum_filter]
  apply sum_congr rfl
  intro t _
  by_cases h : t.card ≤ r
  · simp only [pairWeight, ite_eq_left h, ← mul_sum]
    have outside : ∑ u ∈ remainder.powerset, relativeWeight p remainder u = 1 := by
      simp [relativeWeight, sum_pow_mul_eq_add_pow]
    rw [outside, mul_one]
  · simp [pairWeight, h]

/-- The number of sampled vertices in a fixed tested set has the binomial law. -/
theorem bernoulliMass_card_inter_le (p : ℝ) (e : Finset α) (r : ℕ) :
    bernoulliMass p (fun s => (s ∩ e).card ≤ r) =
      ∑ j ∈ range (r + 1), (e.card.choose j : ℝ) * (p ^ j * (1 - p) ^ (e.card - j)) := by
  rw [bernoulliMass_card_inter_le_restrict]
  have maps (t : Finset α) (h : t ∈ e.powerset.filter (fun t => t.card ≤ r)) :
      t.card ∈ range (r + 1) := mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro j hj
  have fiber :
      (e.powerset.filter (fun t => t.card ≤ r)).filter (fun t => t.card = j) =
        e.powersetCard j := by
    ext t
    simp only [mem_filter, mem_powerset, mem_powersetCard]
    constructor
    · exact fun ⟨⟨ht, _⟩, h⟩ => ⟨ht, h⟩
    · exact fun ⟨ht, h⟩ => ⟨⟨ht, h ▸ Nat.le_of_lt_succ (mem_range.mp hj)⟩, h⟩
  rw [fiber]
  calc
    _ = ∑ _t ∈ e.powersetCard j, p ^ j * (1 - p) ^ (e.card - j) := by
      apply sum_congr rfl
      intro t ht
      rw [relativeWeight, (mem_powersetCard.mp ht).2]
    _ = _ := by simp [nsmul_eq_mul, card_powersetCard]

/-- Taking a smaller tested set can only increase its lower-tail probability. -/
theorem bernoulliMass_card_inter_le_of_subset {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    {s t : Finset α} (subset : s ⊆ t) (r : ℕ) :
    bernoulliMass p (fun u => (u ∩ t).card ≤ r) ≤
      bernoulliMass p (fun u => (u ∩ s).card ≤ r) := by
  apply sum_le_sum
  intro u _
  by_cases ht : (u ∩ t).card ≤ r
  · have subsetInter : u ∩ s ⊆ u ∩ t := fun _ hx =>
      mem_inter.mpr ⟨(mem_inter.mp hx).1, subset (mem_inter.mp hx).2⟩
    have hs := (card_le_card subsetInter).trans ht
    simp [ht, hs]
  · by_cases hs : (u ∩ s).card ≤ r <;> simp [ht, hs, bernoulliWeight_nonneg hp hp₁]

private theorem bernoulliMass_card_inter_le_sum_bound {p q : ℝ}
    (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hq : 1 / 2 ≤ q) (hmax : 1 - p ≤ q)
    (e : Finset α) {r ℓ : ℕ} (hr : r ≤ ℓ) (he : ℓ ≤ e.card) :
    bernoulliMass p (fun s => (s ∩ e).card ≤ r) ≤
      (∑ j ∈ range (r + 1), (ℓ.choose j : ℝ) * 2 ^ j) * q ^ ℓ := by
  obtain ⟨u, subset, size⟩ := exists_subset_card_eq he
  apply (bernoulliMass_card_inter_le_of_subset hp hp₁ subset r).trans
  rw [bernoulliMass_card_inter_le, size, sum_mul]
  apply sum_le_sum
  intro j hj
  have hle : j ≤ ℓ := (Nat.le_of_lt_succ (mem_range.mp hj)).trans hr
  have qNonneg : 0 ≤ q := by linarith
  have extra : 1 ≤ (2 * q) ^ j := one_le_pow₀ (by linarith)
  have tailBound : q ^ (ℓ - j) ≤ 2 ^ j * q ^ ℓ := by
    calc
      _ = q ^ (ℓ - j) * 1 := by rw [mul_one]
      _ ≤ q ^ (ℓ - j) * (2 * q) ^ j := mul_le_mul_of_nonneg_left extra (pow_nonneg qNonneg _)
      _ = _ := by rw [mul_pow, mul_left_comm, ← pow_add, Nat.sub_add_cancel hle]
  have termBound : p ^ j * (1 - p) ^ (ℓ - j) ≤ 2 ^ j * q ^ ℓ :=
    (mul_le_mul (pow_le_one₀ hp hp₁) (pow_le_pow_left₀ (sub_nonneg.mpr hp₁) hmax _)
      (pow_nonneg (sub_nonneg.mpr hp₁) _) (by norm_num)).trans (by simpa using tailBound)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left termBound (Nat.cast_nonneg _)

/-- An explicit lower-tail bound for a tested set with at least `ℓ` vertices. -/
theorem bernoulliMass_card_inter_le_one_bound {p q : ℝ}
    (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hq : 1 / 2 ≤ q) (hmax : 1 - p ≤ q)
    (e : Finset α) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (he : ℓ ≤ e.card)
    (small : q ^ ℓ ≤ 2 * (1 / 2 : ℝ) ^ ℓ) :
    bernoulliMass p (fun s => (s ∩ e).card ≤ 1) ≤ 8 * ℓ * (1 / 2 : ℝ) ^ ℓ := by
  have h := bernoulliMass_card_inter_le_sum_bound hp hp₁ hq hmax e hℓ he
  norm_num [sum_range_succ] at h
  have bound : (1 + (ℓ : ℝ) * 2) ≤ 4 * ℓ := by
    have hz : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    linarith
  have base : 0 ≤ q := by linarith
  have coeff : 0 ≤ 4 * (ℓ : ℝ) := by positivity
  calc
    _ ≤ (1 + (ℓ : ℝ) * 2) * q ^ ℓ := h
    _ ≤ (4 * (ℓ : ℝ)) * q ^ ℓ := mul_le_mul_of_nonneg_right bound (pow_nonneg base _)
    _ ≤ (4 * (ℓ : ℝ)) * (2 * (1 / 2 : ℝ) ^ ℓ) := mul_le_mul_of_nonneg_left small coeff
    _ = _ := by ring

/-- An explicit lower-tail bound for at most two sampled vertices. -/
theorem bernoulliMass_card_inter_le_two_bound {p q : ℝ}
    (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hq : 1 / 2 ≤ q) (hmax : 1 - p ≤ q)
    (e : Finset α) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (he : ℓ ≤ e.card)
    (small : q ^ ℓ ≤ 2 * (1 / 2 : ℝ) ^ ℓ) :
    bernoulliMass p (fun s => (s ∩ e).card ≤ 2) ≤ 16 * (ℓ : ℝ) ^ 2 * (1 / 2 : ℝ) ^ ℓ := by
  have h := bernoulliMass_card_inter_le_sum_bound hp hp₁ hq hmax e hℓ he
  norm_num [sum_range_succ, Nat.cast_choose_two] at h
  have bound : (1 + (ℓ : ℝ) * 2 + (ℓ * (ℓ - 1) / 2 : ℝ) * 4) ≤ 8 * (ℓ : ℝ) ^ 2 := by
    have hz : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    nlinarith only [hz, sq_nonneg ((ℓ : ℝ) - 2)]
  have base : 0 ≤ q := by linarith
  have coeff : 0 ≤ 8 * (ℓ : ℝ) ^ 2 := by positivity
  calc
    _ ≤ (1 + (ℓ : ℝ) * 2 + (ℓ * (ℓ - 1) / 2 : ℝ) * 4) * q ^ ℓ := h
    _ ≤ (8 * (ℓ : ℝ) ^ 2) * q ^ ℓ := mul_le_mul_of_nonneg_right bound (pow_nonneg base _)
    _ ≤ (8 * (ℓ : ℝ) ^ 2) * (2 * (1 / 2 : ℝ) ^ ℓ) := mul_le_mul_of_nonneg_left small coeff
    _ = _ := by ring

omit [DecidableEq α] in
theorem bernoulliMass_nonneg (Valid : Finset α → Prop) [DecidablePred Valid]
    {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) : 0 ≤ bernoulliMass p Valid := by
  apply sum_nonneg
  intro s _
  by_cases h : Valid s <;> simp [h, bernoulliWeight_nonneg hp hp₁]

/-- The witness bound and Harris give a uniform upper bound for the first weighted moment. -/
theorem weightedEssential_le (family : Finset (Finset α))
    {p q : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hq : 1 / 2 ≤ q) (hmax : 1 - p ≤ q)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (size : ∀ e ∈ family, ℓ ≤ e.card)
    (small : q ^ ℓ ≤ 2 * (1 / 2 : ℝ) ^ ℓ) :
    weightedMoment (hits family) p (fun s => (essential (hits family) s).card) ≤
      bernoulliMass p (hits family) * (8 * family.card * ℓ * (1 / 2 : ℝ) ^ ℓ) := by
  apply (weightedMoment_le_witness_sum (hits family) (hits_monotone family)
    (fun s => (essential (hits family) s).card) family 1 hp hp₁
    (essential_card_le_witnesses family)).trans
  apply mul_le_mul_of_nonneg_left _ (bernoulliMass_nonneg _ hp hp₁)
  calc
    _ ≤ ∑ _e ∈ family, 8 * (ℓ : ℝ) * (1 / 2 : ℝ) ^ ℓ := by
      apply sum_le_sum
      intro e he
      exact bernoulliMass_card_inter_le_one_bound hp hp₁ hq hmax e hℓ (size e he) small
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- The analogous weighted bound for obstructing pairs. -/
theorem weightedObstructingPairs_le (family : Finset (Finset α))
    {p q : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hq : 1 / 2 ≤ q) (hmax : 1 - p ≤ q)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (size : ∀ e ∈ family, ℓ ≤ e.card)
    (small : q ^ ℓ ≤ 2 * (1 / 2 : ℝ) ^ ℓ) :
    weightedMoment (hits family) p (fun s => (obstructingPairs (hits family) s).card) ≤
      bernoulliMass p (hits family) * (16 * family.card * (ℓ : ℝ) ^ 2 * (1 / 2 : ℝ) ^ ℓ) := by
  apply (weightedMoment_le_witness_sum (hits family) (hits_monotone family)
    (fun s => (obstructingPairs (hits family) s).card) family 2 hp hp₁
    (fun s _ => obstructingPairs_card_le_witnesses family s)).trans
  apply mul_le_mul_of_nonneg_left _ (bernoulliMass_nonneg _ hp hp₁)
  calc
    _ ≤ ∑ _e ∈ family, 16 * (ℓ : ℝ) ^ 2 * (1 / 2 : ℝ) ^ ℓ := by
      apply sum_le_sum
      intro e he
      exact bernoulliMass_card_inter_le_two_bound hp hp₁ hq hmax e hℓ (size e he) small
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end DominationUnimodality
