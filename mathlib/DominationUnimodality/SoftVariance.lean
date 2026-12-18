module

public import DominationUnimodality.SoftCoupling
public import DominationUnimodality.ExtraChoices
public import DominationUnimodality.WeightedWindow
public import DominationUnimodality.BlockLaws
public import DominationUnimodality.BundleLaws
public import DominationUnimodality.BundleMoments
public import DominationUnimodality.ProductMoments
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Second-moment estimates for the coupled size on one status fiber. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {m a b q : ℕ} {r : Fin m → ℕ} {E : Finset (Fin m × Fin m)}

/-- Mean size of a uniform nonempty bundle. -/
noncomputable def softNonemptyMean (s : ℕ) : ℝ :=
  countMean (univ.filter Finset.Nonempty) (fun t : Finset (Fin s) => (t.card : ℝ))

theorem softNonemptyMean_eq (s : ℕ) :
    softNonemptyMean s = (s : ℝ) / (2 * bundleHitMass s) := by
  unfold softNonemptyMean
  rw [countMean_nonemptyBundle, nonemptyBundleMean_size]

/-- Expected filled size of one block given its bundle choices. -/
noncomputable def softFilledMean (B : Finset (Fin m ⊕ Fin m)) (v : Fin m ⊕ Fin m)
    (chv : ∀ j : Fin (expanderBundleNumbers q r v), Finset (Fin (expanderWidths m a b v))) : ℝ :=
  ∑ j, if v ∈ B ∧ chv j = ∅ then softNonemptyMean (expanderWidths m a b v) else ((chv j).card : ℝ)

/-- Expected filled size given all bundle choices. -/
noncomputable def softMF (B : Finset (Fin m ⊕ Fin m))
    (ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b)) : ℝ :=
  ∑ v, softFilledMean B v (ch v)

/-- The per-block center for one isolated status. -/
noncomputable def softμ' (I : Finset (Fin m ⊕ Fin m)) (v : Fin m ⊕ Fin m) : ℝ :=
  expanderMeanGood a b q r v - (if v ∈ I then expanderMeanGap a b q r v else 0)

/-- Centered filled mean of one block. -/
noncomputable def softXi (B I : Finset (Fin m ⊕ Fin m)) (v : Fin m ⊕ Fin m)
    (chv : ∀ j : Fin (expanderBundleNumbers q r v), Finset (Fin (expanderWidths m a b v))) : ℝ :=
  softFilledMean B v chv - softμ' (a:=a) (b:=b) (q:=q) (r:=r) I v

theorem softμ'_notMem {I : Finset (Fin m ⊕ Fin m)} {v : Fin m ⊕ Fin m} (hv : v ∉ I) :
    softμ' (a:=a) (b:=b) (q:=q) (r:=r) I v = expanderMeanGood a b q r v := by
  unfold softμ'
  rw [ite_eq_right hv, sub_zero]

theorem softμ'_mem {I : Finset (Fin m ⊕ Fin m)} {v : Fin m ⊕ Fin m} (hv : v ∈ I) :
    softμ' (a:=a) (b:=b) (q:=q) (r:=r) I v = countMean (badBlockSelections (expanderBundleNumbers q r v)
      (expanderWidths m a b v)) bundleBlockSize := by
  unfold softμ' expanderMeanGap expanderMeanGood
  rw [ite_eq_left hv]
  ring

theorem softμ'_sum (I : Finset (Fin m ⊕ Fin m)) :
    (∑ v, softμ' (a:=a) (b:=b) (q:=q) (r:=r) I v) = expanderStatusMean a b q r I := by
  unfold expanderStatusMean softμ'
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
  congr 2
  ext v
  simp

theorem softFilledMean_of_notMemB {B : Finset (Fin m ⊕ Fin m)} {v : Fin m ⊕ Fin m}
    (hv : v ∉ B) (chv : ∀ j : Fin (expanderBundleNumbers q r v),
      Finset (Fin (expanderWidths m a b v))) :
    softFilledMean B v chv = bundleBlockSize chv := by
  unfold softFilledMean bundleBlockSize
  apply sum_congr rfl
  intro j _
  rw [ite_eq_right (fun h => hv h.1)]

theorem softExpanderMeanGood_eq (hw : ∀ v, 0 < expanderWidths m a b v) (v : Fin m ⊕ Fin m) :
    expanderMeanGood a b q r v =
      (expanderBundleNumbers q r v : ℝ) * softNonemptyMean (expanderWidths m a b v) := by
  unfold expanderMeanGood
  rw [countMean_goodBlock _ (hw v), softNonemptyMean_eq]
  ring

theorem softXi_eq_sum (hw : ∀ v, 0 < expanderWidths m a b v)
    {B I : Finset (Fin m ⊕ Fin m)} {v : Fin m ⊕ Fin m} (hvB : v ∈ B) (hvI : v ∉ I)
    (chv : ∀ j : Fin (expanderBundleNumbers q r v), Finset (Fin (expanderWidths m a b v))) :
    softXi B I v chv =
      ∑ j, (if chv j = ∅ then (0:ℝ) else ((chv j).card : ℝ) -
        softNonemptyMean (expanderWidths m a b v)) := by
  classical
  have hq : (expanderBundleNumbers q r v : ℝ) * softNonemptyMean (expanderWidths m a b v) =
      ∑ _j : Fin (expanderBundleNumbers q r v), softNonemptyMean (expanderWidths m a b v) := by
    rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold softXi softFilledMean
  rw [softμ'_notMem hvI, softExpanderMeanGood_eq hw v, hq, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hj : chv j = ∅ <;> simp [hvB, hj]

theorem softXi_of_notMemB {B I : Finset (Fin m ⊕ Fin m)} {v : Fin m ⊕ Fin m}
    (hvB : v ∉ B) (chv : ∀ j : Fin (expanderBundleNumbers q r v),
      Finset (Fin (expanderWidths m a b v))) :
    softXi B I v chv = bundleBlockSize chv - softμ' (a:=a) (b:=b) (q:=q) (r:=r) I v := by
  unfold softXi
  rw [softFilledMean_of_notMemB hvB]

theorem sum_sub_countMean_eq_zero {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    ∑ x ∈ s, (f x - countMean s f) = 0 := by
  rw [Finset.sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  unfold countMean
  have hmul : (s.card : ℝ) * ((∑ x ∈ s, f x) / (s.card : ℝ)) = ∑ x ∈ s, f x := by
    rw [mul_comm, div_mul_cancel₀ _ hcard]
  rw [hmul, sub_self]

theorem softVarSizeℕ_cast_sum (ch : BlockBundlePick (expanderBundleNumbers q r)
    (expanderWidths m a b)) :
    (softVarSizeℕ ch : ℝ) = ∑ v, ∑ j, ((ch v j).card : ℝ) := by
  simp only [softVarSizeℕ, Nat.cast_sum]

theorem sum_subtype_card_sub_mean_eq_zero {s : ℕ} (hs : 0 < s) :
    (∑ t : {t : Finset (Fin s) // t.Nonempty},
      (((t.1).card : ℝ) - softNonemptyMean s)) = 0 := by
  classical
  let e : {t : Finset (Fin s) // t.Nonempty} ≃
      {t : Finset (Fin s) // t ∈ univ.filter Finset.Nonempty} :=
    { toFun := fun t => ⟨t.1, mem_filter.mpr ⟨mem_univ _, t.2⟩⟩
      invFun := fun t => ⟨t.1, (mem_filter.mp t.2).2⟩
      left_inv := fun t => Subtype.ext rfl
      right_inv := fun t => Subtype.ext rfl }
  have hsum : (∑ t : {t : Finset (Fin s) // t.Nonempty},
        (((t.1).card : ℝ) - softNonemptyMean s)) =
      ∑ t ∈ (univ : Finset (Finset (Fin s))).filter Finset.Nonempty, (((t).card : ℝ) - softNonemptyMean s) := by
    calc
      _ = ∑ u : {t : Finset (Fin s) // t ∈ univ.filter Finset.Nonempty},
            (((u.1).card : ℝ) - softNonemptyMean s) :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ t ∈ (univ : Finset (Finset (Fin s))).filter Finset.Nonempty, (((t).card : ℝ) - softNonemptyMean s) := by
        change (∑ u ∈ ((univ : Finset (Finset (Fin s))).filter Finset.Nonempty).attach,
          (((u.1).card : ℝ) - softNonemptyMean s)) =
          ∑ t ∈ (univ : Finset (Finset (Fin s))).filter Finset.Nonempty, (((t).card : ℝ) - softNonemptyMean s)
        exact Finset.sum_attach ((univ : Finset (Finset (Fin s))).filter Finset.Nonempty)
          (fun t => ((t.card : ℝ) - softNonemptyMean s))
  rw [hsum]
  exact sum_sub_countMean_eq_zero _ ⟨{⟨0, hs⟩}, mem_filter.mpr ⟨mem_univ _, singleton_nonempty _⟩⟩ _

/-- Empty-bundle count of one block choice. -/
def softBundleEmptyCount {n s : ℕ} (a : Fin n → Finset (Fin s)) : ℕ :=
  (emptyBundleIndices a).card

/-- Empty count of the remaining blocks in a split choice. -/
def softRestCount {v : Fin m ⊕ Fin m}
    (rest : ∀ w : {w // w ≠ v}, ∀ j : Fin (expanderBundleNumbers q r w.1),
      Finset (Fin (expanderWidths m a b w.1))) (w : Fin m ⊕ Fin m) : ℕ :=
  if h : w = v then 0 else softBundleEmptyCount (rest ⟨w, h⟩)

/-- Empty count at the end opposite `v` for an incident block edge. -/
def softOppCount {v : Fin m ⊕ Fin m}
    (rest : ∀ w : {w // w ≠ v}, ∀ j : Fin (expanderBundleNumbers q r w.1),
      Finset (Fin (expanderWidths m a b w.1))) (e : (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) : ℕ :=
  if e.1 = v then softRestCount rest e.2 else softRestCount rest e.1

/-- The part of the soft weight independent of the updated block. -/
noncomputable def softC0 (X : Finset (Fin m ⊕ Fin m)) (v : Fin m ⊕ Fin m)
    (rest : ∀ w : {w // w ≠ v}, ∀ j : Fin (expanderBundleNumbers q r w.1),
      Finset (Fin (expanderWidths m a b w.1))) : ℝ :=
  (∏ e ∈ (softBlockEdges E).filter (fun e => ¬(e.1 = v ∨ e.2 = v)),
    (1/2 : ℝ)^(48 * (softRestCount rest e.1 : ℝ) * (softRestCount rest e.2 : ℝ))) *
    (if ∀ w : {w // w ≠ v}, 0 < softRestCount rest w.1 ↔ w.1 ∈ X then 1 else 0)

/-- The incident-edge penalty as a function of the updated empty count. -/
noncomputable def softPsi (v : Fin m ⊕ Fin m)
    (rest : ∀ w : {w // w ≠ v}, ∀ j : Fin (expanderBundleNumbers q r w.1),
      Finset (Fin (expanderWidths m a b w.1))) (k : ℕ) : ℝ :=
  ∏ e ∈ (softBlockEdges E).filter (fun e => e.1 = v ∨ e.2 = v),
    (1/2 : ℝ)^(48 * (k : ℝ) * (softOppCount rest e : ℝ))

/-- The soft weight of bundle choices on one status fiber. -/
noncomputable def softWp (X : Finset (Fin m ⊕ Fin m))
    (ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b)) : ℝ :=
  (1/2 : ℝ)^((softForcedSet E ch).card) * (if softStatusOf ch = X then 1 else 0)

theorem softWp_nonneg (X : Finset (Fin m ⊕ Fin m))
    (ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b)) :
    0 ≤ softWp (E:=E) X ch := by
  unfold softWp
  apply mul_nonneg (pow_nonneg (by norm_num) _)
  split <;> norm_num

theorem softWp_piSplitAt (X : Finset (Fin m ⊕ Fin m)) (v : Fin m ⊕ Fin m)
    (chv : ∀ j : Fin (expanderBundleNumbers q r v), Finset (Fin (expanderWidths m a b v)))
    (rest : ∀ w : {w // w ≠ v}, ∀ j : Fin (expanderBundleNumbers q r w.1),
      Finset (Fin (expanderWidths m a b w.1))) :
    softWp (E:=E) X ((Equiv.piSplitAt v (fun w => ∀ j : Fin (expanderBundleNumbers q r w),
      Finset (Fin (expanderWidths m a b w)))).symm (chv, rest)) =
      softC0 (E:=E) X v rest *
        (if 0 < softBundleEmptyCount chv ↔ v ∈ X then 1 else 0) *
        softPsi (E:=E) v rest (softBundleEmptyCount chv) := by
  classical
  set ch := (Equiv.piSplitAt v (fun w => ∀ j : Fin (expanderBundleNumbers q r w),
    Finset (Fin (expanderWidths m a b w)))).symm (chv, rest) with hch
  have happly_v : ch v = chv := by
    rw [hch]
    simp [Equiv.piSplitAt]
  have happly_ne : ∀ {w : Fin m ⊕ Fin m} (h : w ≠ v), ch w = rest ⟨w, h⟩ := by
    intro w h
    rw [hch]
    simp [Equiv.piSplitAt, h]
  have hcount : ∀ w, softEmptyCounts ch w =
      (if h : w = v then softBundleEmptyCount chv else softRestCount rest w) := by
    intro w
    by_cases h : w = v
    · have h' : v = w := h.symm
      subst h'
      rw [dite_eq_left rfl]
      show (emptyBundleIndices (ch v)).card = (emptyBundleIndices chv).card
      rw [happly_v]
    · rw [dite_eq_right h]
      unfold softRestCount
      rw [dite_eq_right h]
      show (emptyBundleIndices (ch w)).card = (emptyBundleIndices (rest ⟨w, h⟩)).card
      rw [happly_ne h]
  have hforced : (1/2 : ℝ)^((softForcedSet E ch).card) =
      (∏ e ∈ (softBlockEdges E).filter (fun e => e.1 = v ∨ e.2 = v),
        (1/2 : ℝ)^(48 * (softBundleEmptyCount chv : ℝ) * (softOppCount rest e : ℝ))) *
        (∏ e ∈ (softBlockEdges E).filter (fun e => ¬(e.1 = v ∨ e.2 = v)),
          (1/2 : ℝ)^(48 * (softRestCount rest e.1 : ℝ) * (softRestCount rest e.2 : ℝ))) := by
    rw [← Real.rpow_natCast, softForcedSet_card, Finset.mul_sum,
      Real.rpow_sum_of_pos (show (0:ℝ) < 1/2 by norm_num),
      ← Finset.prod_filter_mul_prod_filter_not (softBlockEdges E) (fun e : (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m) => e.1 = v ∨ e.2 = v)]
    congr 1
    · apply prod_congr rfl
      intro e he
      obtain ⟨heJ, hinc⟩ := mem_filter.mp he
      have hloop : e.1 ≠ e.2 := softBlockEdges_loopless E e heJ
      by_cases h1 : e.1 = v
      · have h2 : e.2 ≠ v := fun h => hloop (h1.trans h.symm)
        rw [hcount e.1, hcount e.2, dite_eq_left h1, dite_eq_right h2]
        unfold softOppCount
        rw [ite_eq_left h1]
        congr 1
        ring
      · have h2 : e.2 = v := hinc.resolve_left h1
        rw [hcount e.1, hcount e.2, dite_eq_right h1, dite_eq_left h2]
        unfold softOppCount
        rw [ite_eq_right h1]
        congr 1
        ring
    · apply prod_congr rfl
      intro e he
      obtain ⟨heJ, hnot⟩ := mem_filter.mp he
      have h1 : e.1 ≠ v := fun h => hnot (Or.inl h)
      have h2 : e.2 ≠ v := fun h => hnot (Or.inr h)
      rw [hcount e.1, hcount e.2, dite_eq_right h1, dite_eq_right h2]
      congr 1
      ring
  have hstatusiff : (softStatusOf ch = X) ↔
      ((∀ w : {w // w ≠ v}, 0 < softRestCount rest w.1 ↔ w.1 ∈ X) ∧
        (0 < softBundleEmptyCount chv ↔ v ∈ X)) := by
    have step1 : (softStatusOf ch = X) ↔ ∀ w, 0 < softEmptyCounts ch w ↔ w ∈ X := by
      rw [Finset.ext_iff]
      apply forall_congr'
      intro w
      exact iff_congr (softStatusOf_pos_iff ch w).symm Iff.rfl
    refine step1.trans ?_
    constructor
    · intro h
      refine ⟨fun w => ?_, ?_⟩
      · have hw := h w.1
        rw [hcount w.1, dite_eq_right w.2] at hw
        exact hw
      · have hv := h v
        rw [hcount v, dite_eq_left rfl] at hv
        exact hv
    · rintro ⟨h1, h2⟩ w
      rw [hcount w]
      by_cases hw : w = v
      · subst hw
        rw [dite_eq_left rfl]
        exact h2
      · rw [dite_eq_right hw]
        exact h1 ⟨w, hw⟩
  have hind : (if softStatusOf ch = X then (1:ℝ) else 0) =
      (if ∀ w : {w // w ≠ v}, 0 < softRestCount rest w.1 ↔ w.1 ∈ X then 1 else 0) *
        (if 0 < softBundleEmptyCount chv ↔ v ∈ X then 1 else 0) := by
    by_cases h1 : (∀ w : {w // w ≠ v}, 0 < softRestCount rest w.1 ↔ w.1 ∈ X) <;>
      by_cases h2 : (0 < softBundleEmptyCount chv ↔ v ∈ X)
    · rw [ite_eq_left (hstatusiff.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2, mul_one]
    · rw [ite_eq_right (fun h => h2 (hstatusiff.mp h).2), ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right (fun h => h1 (hstatusiff.mp h).1), ite_eq_right h1, zero_mul]
    · rw [ite_eq_right (fun h => h1 (hstatusiff.mp h).1), ite_eq_right h1, zero_mul]
  unfold softWp softC0 softPsi
  rw [hforced, hind]
  ring

theorem softUpdate_eq_symm (v : Fin m ⊕ Fin m)
    (x : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b))
    (chv : ∀ j : Fin (expanderBundleNumbers q r v), Finset (Fin (expanderWidths m a b v))) :
    Function.update x v chv =
      (Equiv.piSplitAt v (fun w => ∀ j : Fin (expanderBundleNumbers q r w),
        Finset (Fin (expanderWidths m a b w)))).symm
        (chv, ((Equiv.piSplitAt v (fun w => ∀ j : Fin (expanderBundleNumbers q r w),
          Finset (Fin (expanderWidths m a b w)))) x).2) := by
  classical
  have h2 : (x v, ((Equiv.piSplitAt v (fun w => ∀ j : Fin (expanderBundleNumbers q r w),
        Finset (Fin (expanderWidths m a b w)))) x).2) =
      (Equiv.piSplitAt v (fun w => ∀ j : Fin (expanderBundleNumbers q r w),
        Finset (Fin (expanderWidths m a b w)))) x := Prod.ext rfl rfl
  calc
    _ = Function.update ((Equiv.piSplitAt v (fun w => ∀ j : Fin (expanderBundleNumbers q r w),
        Finset (Fin (expanderWidths m a b w)))).symm
        (x v, ((Equiv.piSplitAt v (fun w => ∀ j : Fin (expanderBundleNumbers q r w),
          Finset (Fin (expanderWidths m a b w)))) x).2)) v chv := by
      rw [h2, Equiv.symm_apply_apply]
    _ = _ := (piSplitAt_symm_eq_update (A := fun w => ∀ j : Fin (expanderBundleNumbers q r w),
      Finset (Fin (expanderWidths m a b w))) v (x v) chv _).symm

theorem softFilled_sub_mf_eq_sum (B : Finset (Fin m ⊕ Fin m))
    (ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b))
    (g : SoftFill m a b q r) :
    (softVarSizeℕ (softFilled B ch g) : ℝ) - softMF B ch =
      ∑ v, ∑ j, (if v ∈ B ∧ ch v j = ∅ then
        (((g v j).1.card : ℝ) - softNonemptyMean (expanderWidths m a b v)) else 0) := by
  classical
  unfold softMF softFilledMean
  rw [softVarSizeℕ_cast_sum]
  simp only [← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro j _
  by_cases hc : (v ∈ B ∧ ch v j = ∅) <;> simp [softFilled, hc]

theorem softFilled_sub_mf_sum_g_eq_zero (hw : ∀ v, 0 < expanderWidths m a b v)
    (B : Finset (Fin m ⊕ Fin m))
    (ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b)) :
    (∑ g : SoftFill m a b q r,
      ((softVarSizeℕ (softFilled B ch g) : ℝ) - softMF B ch)) = 0 := by
  classical
  have : Nonempty (SoftFill m a b q r) :=
    ⟨fun v j => ⟨{⟨0, hw v⟩}, singleton_nonempty _⟩⟩
  have hperj : ∀ (v : Fin m ⊕ Fin m) (j : Fin (expanderBundleNumbers q r v)),
      countMean (univ : Finset {t : Finset (Fin (expanderWidths m a b v)) // t.Nonempty})
        (fun t => if v ∈ B ∧ ch v j = ∅ then
          (((t.1).card : ℝ) - softNonemptyMean (expanderWidths m a b v)) else 0) = 0 := by
    intro v j
    by_cases hc : (v ∈ B ∧ ch v j = ∅)
    · have hfun : (fun t : {t : Finset (Fin (expanderWidths m a b v)) // t.Nonempty} =>
          if v ∈ B ∧ ch v j = ∅ then (((t.1).card : ℝ) -
            softNonemptyMean (expanderWidths m a b v)) else 0) =
          (fun t => (((t.1).card : ℝ) - softNonemptyMean (expanderWidths m a b v))) := by
        funext t
        rw [ite_eq_left hc]
      rw [hfun]
      unfold countMean
      rw [sum_subtype_card_sub_mean_eq_zero (hw v)]
      simp
    · have hfun : (fun t : {t : Finset (Fin (expanderWidths m a b v)) // t.Nonempty} =>
          if v ∈ B ∧ ch v j = ∅ then (((t.1).card : ℝ) -
            softNonemptyMean (expanderWidths m a b v)) else 0) = (fun _ => (0:ℝ)) := by
        funext t
        rw [ite_eq_right hc]
      rw [hfun]
      exact countMean_const _ ⟨⟨{⟨0, hw v⟩}, singleton_nonempty _⟩, mem_univ _⟩ 0
  have : ∀ v, Nonempty (∀ j : Fin (expanderBundleNumbers q r v),
      {t : Finset (Fin (expanderWidths m a b v)) // t.Nonempty}) :=
    fun v => ⟨fun j => ⟨{⟨0, hw v⟩}, singleton_nonempty _⟩⟩
  have : ∀ v, ∀ _j : Fin (expanderBundleNumbers q r v),
      Nonempty {t : Finset (Fin (expanderWidths m a b v)) // t.Nonempty} :=
    fun v _ => ⟨⟨{⟨0, hw v⟩}, singleton_nonempty _⟩⟩
  have hmean0 : countMean (univ : Finset (SoftFill m a b q r))
      (fun g => ∑ v, ∑ j, (if v ∈ B ∧ ch v j = ∅ then
        (((g v j).1.card : ℝ) - softNonemptyMean (expanderWidths m a b v)) else 0)) = 0 := by
    refine (countMean_uniform_product (I := Fin m ⊕ Fin m)
      (C := fun v => ∀ j : Fin (expanderBundleNumbers q r v),
        {t : Finset (Fin (expanderWidths m a b v)) // t.Nonempty})
      (f := fun v (gv : ∀ j : Fin (expanderBundleNumbers q r v),
        {t : Finset (Fin (expanderWidths m a b v)) // t.Nonempty}) =>
        ∑ j, (if v ∈ B ∧ ch v j = ∅ then (((gv j).1.card : ℝ) -
          softNonemptyMean (expanderWidths m a b v)) else 0))).trans ?_
    apply sum_eq_zero
    intro v _
    refine (@countMean_uniform_product _ _ _ _ _
      (fun _j => ⟨⟨{⟨0, hw v⟩}, singleton_nonempty _⟩⟩)
      (fun j (t : {t : Finset (Fin (expanderWidths m a b v)) // t.Nonempty}) =>
        if v ∈ B ∧ ch v j = ∅ then (((t.1).card : ℝ) -
          softNonemptyMean (expanderWidths m a b v)) else 0)).trans ?_
    exact (sum_congr rfl (fun j _ => hperj v j)).trans Finset.sum_const_zero
  have hsum0 : (∑ g : SoftFill m a b q r, ∑ v, ∑ j, (if v ∈ B ∧ ch v j = ∅ then
        (((g v j).1.card : ℝ) - softNonemptyMean (expanderWidths m a b v)) else 0)) = 0 := by
    unfold countMean at hmean0
    exact (div_eq_zero_iff.mp hmean0).resolve_right
      (by exact_mod_cast Fintype.card_pos.ne')
  calc
    _ = ∑ g : SoftFill m a b q r, ∑ v, ∑ j, (if v ∈ B ∧ ch v j = ∅ then
          (((g v j).1.card : ℝ) - softNonemptyMean (expanderWidths m a b v)) else 0) := by
      apply sum_congr rfl
      intro g _
      exact softFilled_sub_mf_eq_sum B ch g
    _ = 0 := hsum0


theorem countMean_const' {α : Type*} (s : Finset α) (hs : s.Nonempty) (c : ℝ) :
    countMean s (fun _ => c) = c := by
  have hcard : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr hs).ne'
  unfold countMean
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ c hcard]

theorem countSecondMoment_const' {α : Type*} (s : Finset α) (c : ℝ) :
    countSecondMoment s (fun _ => c) c = 0 := by
  unfold countSecondMoment
  by_cases hs : s.Nonempty
  · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact countMean_const' s hs 0
  · rw [not_nonempty_iff_eq_empty] at hs
    simp [hs, countMean]

theorem softNonemptyMean_nonneg (s : ℕ) : 0 ≤ softNonemptyMean s := by
  unfold softNonemptyMean countMean
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro t _
  exact Nat.cast_nonneg _

theorem softNonemptyMean_le (s : ℕ) : softNonemptyMean s ≤ (s : ℝ) := by
  unfold softNonemptyMean countMean
  by_cases hs : ((univ : Finset (Finset (Fin s))).filter Finset.Nonempty).Nonempty
  · have hcard : (((univ : Finset (Finset (Fin s))).filter Finset.Nonempty).card : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr hs).ne'
    rw [div_le_iff₀ (by exact_mod_cast card_pos.mpr hs)]
    calc (∑ t ∈ ((univ : Finset (Finset (Fin s))).filter Finset.Nonempty), ((t.card : ℝ)))
        ≤ (((univ : Finset (Finset (Fin s))).filter Finset.Nonempty).card : ℝ) * (s : ℝ) := by
          rw [← nsmul_eq_mul]
          exact sum_le_card_nsmul _ _ _ (fun t _ => by
            have h := card_le_univ t
            simp only [Fintype.card_fin] at h
            exact_mod_cast h)
      _ = (s : ℝ) * (((univ : Finset (Finset (Fin s))).filter Finset.Nonempty).card : ℝ) := by ring
  · rw [not_nonempty_iff_eq_empty] at hs
    simp [hs]

theorem softNonempty_filter_card (s : ℕ) :
    ((univ.filter Finset.Nonempty : Finset (Finset (Fin s))).card : ℝ) = (2:ℝ)^s - 1 := by
  have hset : (univ.filter Finset.Nonempty : Finset (Finset (Fin s))) = univ \ {∅} := by
    ext t
    simp [Finset.nonempty_iff_ne_empty]
  rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin, Finset.card_singleton,
    Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

theorem softNonempty_secondMoment_le (s : ℕ) (hs : 0 < s) :
    countSecondMoment (univ.filter Finset.Nonempty)
      (fun t : Finset (Fin s) => (t.card : ℝ)) (softNonemptyMean s) ≤ (s : ℝ) + 2 := by
  have hne : (univ.filter Finset.Nonempty : Finset (Finset (Fin s))).Nonempty :=
    ⟨{⟨0, hs⟩}, mem_filter.mpr ⟨mem_univ _, singleton_nonempty _⟩⟩
  have hshift := countSecondMoment_shift (univ.filter Finset.Nonempty)
    (fun t : Finset (Fin s) => (t.card : ℝ)) ((s : ℝ) / 2) hne
  have hmean : countMean (univ.filter Finset.Nonempty)
      (fun t : Finset (Fin s) => (t.card : ℝ)) = softNonemptyMean s := rfl
  rw [hmean] at hshift
  have hle1 : countSecondMoment (univ.filter Finset.Nonempty)
      (fun t : Finset (Fin s) => (t.card : ℝ)) (softNonemptyMean s) ≤
      countSecondMoment (univ.filter Finset.Nonempty)
        (fun t : Finset (Fin s) => (t.card : ℝ)) ((s : ℝ) / 2) := by
    rw [hshift]
    have hnn : (0:ℝ) ≤ (softNonemptyMean s - (s : ℝ) / 2)^2 := sq_nonneg _
    linarith
  refine hle1.trans ?_
  have hcardpos : (0:ℝ) < ((univ.filter Finset.Nonempty : Finset (Finset (Fin s))).card : ℝ) := by
    exact_mod_cast card_pos.mpr hne
  have hsumle : (∑ t ∈ (univ.filter Finset.Nonempty : Finset (Finset (Fin s))),
        ((t.card : ℝ) - (s : ℝ) / 2)^2) ≤
      ∑ t : Finset (Fin s), ((t.card : ℝ) - (s : ℝ) / 2)^2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro t _ _
    exact sq_nonneg _
  have huniv : (∑ t : Finset (Fin s), ((t.card : ℝ) - (s : ℝ) / 2)^2) =
      (2:ℝ)^s * ((s : ℝ) / 4) := by
    have hv := countVariance_univ_subsets (V := Fin s)
    rw [countMean_univ_subsets] at hv
    simp only [Fintype.card_fin] at hv
    unfold countSecondMoment countMean at hv
    have hcard : ((univ : Finset (Finset (Fin s))).card : ℝ) = (2:ℝ)^s := by
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
      push_cast
      ring
    rw [hcard] at hv
    have h2s : ((2:ℝ)^s) ≠ 0 := by positivity
    have hsum := (div_eq_iff h2s).mp hv
    rw [hsum]
    ring
  unfold countSecondMoment countMean
  rw [softNonempty_filter_card]
  have hden : (0:ℝ) < (2:ℝ)^s - 1 := by
    have h2 : (2:ℝ) ≤ (2:ℝ)^s := by
      calc (2:ℝ) = (2:ℝ)^1 := by norm_num
        _ ≤ (2:ℝ)^s := pow_le_pow_right₀ (by norm_num) hs
    linarith
  have hhalf : (2:ℝ)^s / 2 ≤ (2:ℝ)^s - 1 := by
    have h2 : (2:ℝ) ≤ (2:ℝ)^s := by
      calc (2:ℝ) = (2:ℝ)^1 := by norm_num
        _ ≤ (2:ℝ)^s := pow_le_pow_right₀ (by norm_num) hs
    linarith
  calc (∑ t ∈ (univ.filter Finset.Nonempty : Finset (Finset (Fin s))),
          ((t.card : ℝ) - (s : ℝ) / 2)^2) / ((2:ℝ)^s - 1)
      ≤ ((2:ℝ)^s * ((s : ℝ) / 4)) / ((2:ℝ)^s - 1) := by
        apply div_le_div_of_nonneg_right _ hden.le
        rw [← huniv]
        exact hsumle
    _ ≤ ((2:ℝ)^s * ((s : ℝ) / 4)) / ((2:ℝ)^s / 2) := by
        apply div_le_div_of_nonneg_left _ (by positivity) hhalf
        positivity
    _ = (s : ℝ) / 2 := by
        field_simp
        ring
    _ ≤ (s : ℝ) + 2 := by
        have hs0 : (0:ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
        linarith

theorem countMean_subtype_card (s : ℕ) (hs : 0 < s) :
    countMean (univ : Finset {t : Finset (Fin s) // t.Nonempty})
      (fun u => ((u.1.card : ℝ))) = softNonemptyMean s := by
  have hcard : Fintype.card {t : Finset (Fin s) // t.Nonempty} =
      ((univ : Finset (Finset (Fin s))).filter Finset.Nonempty).card := by
    rw [Fintype.card_subtype]
  have hsum : (∑ u : {t : Finset (Fin s) // t.Nonempty}, ((u.1.card : ℝ))) =
      ∑ t ∈ (univ : Finset (Finset (Fin s))).filter Finset.Nonempty, ((t.card : ℝ)) := by
    rw [Finset.sum_filter]
    have h := Fintype.sum_subtype_add_sum_subtype
      (p := fun t : Finset (Fin s) => t.Nonempty)
      (f := fun t : Finset (Fin s) => if t.Nonempty then ((t.card : ℝ)) else 0)
    have h1 : (∑ u : {t : Finset (Fin s) // t.Nonempty}, ((u.1.card : ℝ))) =
        ∑ u : {t : Finset (Fin s) // t.Nonempty},
          (if u.1.Nonempty then ((u.1.card : ℝ)) else 0) := by
      apply Fintype.sum_congr
      intro u
      rw [ite_eq_left u.2]
    have h2 : (∑ u : {t : Finset (Fin s) // ¬t.Nonempty},
        (if u.1.Nonempty then ((u.1.card : ℝ)) else 0)) = 0 := by
      apply sum_eq_zero
      intro u _
      rw [ite_eq_right u.2]
    rw [← h, h1, h2, add_zero]
  unfold softNonemptyMean countMean
  rw [Finset.card_univ, hcard, hsum]

theorem countSecondMoment_subtype_card (s : ℕ) (hs : 0 < s) (μ : ℝ) :
    countSecondMoment (univ : Finset {t : Finset (Fin s) // t.Nonempty})
      (fun u => ((u.1.card : ℝ))) μ =
    countSecondMoment (univ.filter Finset.Nonempty)
      (fun t : Finset (Fin s) => (t.card : ℝ)) μ := by
  have hcard : Fintype.card {t : Finset (Fin s) // t.Nonempty} =
      ((univ : Finset (Finset (Fin s))).filter Finset.Nonempty).card := by
    rw [Fintype.card_subtype]
  have hsum : ∀ F : Finset (Fin s) → ℝ,
      (∑ u : {t : Finset (Fin s) // t.Nonempty}, F u.1) =
        ∑ t ∈ (univ : Finset (Finset (Fin s))).filter Finset.Nonempty, F t := by
    intro F
    rw [Finset.sum_filter]
    have h := Fintype.sum_subtype_add_sum_subtype
      (p := fun t : Finset (Fin s) => t.Nonempty)
      (f := fun t : Finset (Fin s) => if t.Nonempty then F t else 0)
    have h1 : (∑ u : {t : Finset (Fin s) // t.Nonempty}, F u.1) =
        ∑ u : {t : Finset (Fin s) // t.Nonempty},
          (if u.1.Nonempty then F u.1 else 0) := by
      apply Fintype.sum_congr
      intro u
      rw [ite_eq_left u.2]
    have h2 : (∑ u : {t : Finset (Fin s) // ¬t.Nonempty},
        (if u.1.Nonempty then F u.1 else 0)) = 0 := by
      apply sum_eq_zero
      intro u _
      rw [ite_eq_right u.2]
    rw [← h, h1, h2, add_zero]
  unfold countSecondMoment countMean
  rw [Finset.card_univ, hcard]
  congr 1
  exact hsum (fun t => (((t.card : ℝ)) - μ)^2)

theorem softFill_coord_mean (hw : ∀ v, 0 < expanderWidths m a b v)
    (B : Finset (Fin m ⊕ Fin m))
    (ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b)) (v : Fin m ⊕ Fin m) :
    countMean univ (fun gv : ∀ j : Fin (expanderBundleNumbers q r v),
        {t : Finset (Fin (expanderWidths m a b v)) // t.Nonempty} =>
      ∑ j, if v ∈ B ∧ ch v j = ∅ then (((gv j).1.card : ℝ))
        else ((ch v j).card : ℝ)) = softFilledMean B v (ch v) := by
  have : ∀ j : Fin (expanderBundleNumbers q r v),
      Nonempty {t : Finset (Fin (expanderWidths m a b v)) // t.Nonempty} :=
    fun _ => ⟨⟨{⟨0, hw v⟩}, singleton_nonempty _⟩⟩
  refine (@countMean_uniform_product _ _ _ _ _
    (fun j => ⟨⟨{⟨0, hw v⟩}, singleton_nonempty _⟩⟩)
    (fun j (u : {t : Finset (Fin (expanderWidths m a b v)) // t.Nonempty}) =>
      if v ∈ B ∧ ch v j = ∅ then (((u.1).card : ℝ)) else ((ch v j).card : ℝ))).trans ?_
  unfold softFilledMean
  apply sum_congr rfl
  intro j _
  by_cases hcond : v ∈ B ∧ ch v j = ∅
  · simp only [ite_eq_left hcond]
    exact countMean_subtype_card _ (hw v)
  · simp only [ite_eq_right hcond]
    have : Nonempty {t : Finset (Fin (expanderWidths m a b v)) // t.Nonempty} :=
      ⟨⟨{⟨0, hw v⟩}, singleton_nonempty _⟩⟩
    exact countMean_const' univ univ_nonempty _

theorem softFill_secondMoment_le (hw : ∀ v, 0 < expanderWidths m a b v)
    (B : Finset (Fin m ⊕ Fin m))
    (ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b)) :
    countSecondMoment univ
      (fun g : SoftFill m a b q r => (softVarSizeℕ (softFilled B ch g) : ℝ))
      (softMF B ch) ≤
      ∑ v, (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2) := by
  classical
  have : ∀ v, Nonempty (∀ j : Fin (expanderBundleNumbers q r v),
      {t : Finset (Fin (expanderWidths m a b v)) // t.Nonempty}) :=
    fun v => ⟨fun j => ⟨{⟨0, hw v⟩}, singleton_nonempty _⟩⟩
  have hF : ∀ g : SoftFill m a b q r,
      (softVarSizeℕ (softFilled B ch g) : ℝ) =
        ∑ v, ∑ j, if v ∈ B ∧ ch v j = ∅ then (((g v j).1.card : ℝ))
          else ((ch v j).card : ℝ) := by
    intro g
    rw [softVarSizeℕ_cast_sum]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro j _
    unfold softFilled
    by_cases hcond : v ∈ B ∧ ch v j = ∅
    · rw [ite_eq_left hcond, ite_eq_left hcond]
    · rw [ite_eq_right hcond, ite_eq_right hcond]
  have hprod := countSecondMoment_uniform_product
    (I := Fin m ⊕ Fin m)
    (C := fun v => ∀ j : Fin (expanderBundleNumbers q r v),
      {t : Finset (Fin (expanderWidths m a b v)) // t.Nonempty})
    (f := fun v gv => ∑ j, if v ∈ B ∧ ch v j = ∅ then (((gv j).1.card : ℝ))
      else ((ch v j).card : ℝ))
  dsimp only at hprod
  rw [funext hF]
  have hμ : ∀ v, countMean univ (fun gv : ∀ j : Fin (expanderBundleNumbers q r v),
        {t : Finset (Fin (expanderWidths m a b v)) // t.Nonempty} =>
      ∑ j, if v ∈ B ∧ ch v j = ∅ then (((gv j).1.card : ℝ))
        else ((ch v j).card : ℝ)) = softFilledMean B v (ch v) :=
    fun v => softFill_coord_mean hw B ch v
  simp_rw [hμ] at hprod
  unfold softMF
  rw [hprod]
  refine sum_le_sum (fun v _ => ?_)
  have hprod2 := @countSecondMoment_uniform_product _ _ _ _ _
      (fun _ => ⟨⟨{⟨0, hw v⟩}, singleton_nonempty _⟩⟩)
      (fun j (u : {t : Finset (Fin (expanderWidths m a b v)) // t.Nonempty}) =>
        if v ∈ B ∧ ch v j = ∅ then (((u.1).card : ℝ)) else ((ch v j).card : ℝ))
  dsimp only at hprod2
  have hμ2 : ∀ j, countMean univ
      (fun u : {t : Finset (Fin (expanderWidths m a b v)) // t.Nonempty} =>
        if v ∈ B ∧ ch v j = ∅ then (((u.1).card : ℝ)) else ((ch v j).card : ℝ)) =
      if v ∈ B ∧ ch v j = ∅ then softNonemptyMean (expanderWidths m a b v)
        else ((ch v j).card : ℝ) := by
    intro j
    by_cases hcond : v ∈ B ∧ ch v j = ∅
    · simp only [ite_eq_left hcond]
      exact countMean_subtype_card _ (hw v)
    · simp only [ite_eq_right hcond]
      have : Nonempty {t : Finset (Fin (expanderWidths m a b v)) // t.Nonempty} :=
        ⟨⟨{⟨0, hw v⟩}, singleton_nonempty _⟩⟩
      exact countMean_const' univ univ_nonempty _
  simp_rw [hμ2] at hprod2
  unfold softFilledMean
  rw [hprod2]
  calc (∑ j, countSecondMoment univ
          (fun u : {t : Finset (Fin (expanderWidths m a b v)) // t.Nonempty} =>
            if v ∈ B ∧ ch v j = ∅ then (((u.1).card : ℝ)) else ((ch v j).card : ℝ))
          (if v ∈ B ∧ ch v j = ∅ then softNonemptyMean (expanderWidths m a b v)
            else ((ch v j).card : ℝ)))
      ≤ ∑ _j : Fin (expanderBundleNumbers q r v), ((expanderWidths m a b v : ℝ) + 2) := by
        apply sum_le_sum
        intro j _
        by_cases hcond : v ∈ B ∧ ch v j = ∅
        · simp only [ite_eq_left hcond]
          rw [countSecondMoment_subtype_card _ (hw v)]
          exact softNonempty_secondMoment_le _ (hw v)
        · simp only [ite_eq_right hcond]
          rw [countSecondMoment_const']
          have hw0 : (0:ℝ) ≤ (expanderWidths m a b v : ℝ) := Nat.cast_nonneg _
          linarith
    _ = (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem sum_subtype_ne_add {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ι}
    (g : ι → ℕ) : (∑ i : {i // i ≠ j}, g i.1) + g j = ∑ i, g i := by
  have h := Fintype.sum_subtype_add_sum_subtype (p := fun i => i ≠ j) (f := g)
  have h1 : (∑ i : {i // ¬i ≠ j}, g i.1) = g j := by
    rw [Fintype.sum_eq_single ⟨j, by simp⟩]
    intro b hb
    exact (hb (Subtype.ext (not_not.mp b.2))).elim
  rw [h1] at h
  exact h

theorem softFiber_coord_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}
    (j : ι) (κv : ℕ) (F : Finset (Fin w) → ℝ) :
    (∑ f ∈ univ.filter (fun f : ι → Finset (Fin w) =>
        (univ.filter (fun i => f i = ∅)).card = κv), F (f j))
    = ∑ t, F t * ((univ.filter (fun rest : ∀ i : {i // i ≠ j}, Finset (Fin w) =>
        (univ.filter (fun i => rest i = ∅)).card + (if t = ∅ then 1 else 0) = κv)).card : ℝ) := by
  classical
  rw [Finset.sum_filter]
  have hsum := Fintype.sum_equiv (Equiv.piSplitAt j (fun _ : ι => Finset (Fin w)))
    (fun f => if (univ.filter (fun i => f i = ∅)).card = κv then F (f j) else 0)
    (fun p => if (univ.filter (fun i => ((Equiv.piSplitAt j
        (fun _ : ι => Finset (Fin w))).symm p) i = ∅)).card = κv
      then F (((Equiv.piSplitAt j (fun _ : ι => Finset (Fin w))).symm p) j) else 0)
    (fun f => by rw [Equiv.symm_apply_apply])
  rw [hsum, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro t _
  set e := Equiv.piSplitAt j (fun _ : ι => Finset (Fin w)) with he
  have happly : ∀ rest : ∀ i : {i // i ≠ j}, Finset (Fin w), (e.symm (t, rest)) j = t := by
    intro rest
    simp [e, Equiv.piSplitAt]
  have hcount : ∀ rest : ∀ i : {i // i ≠ j}, Finset (Fin w),
      (univ.filter (fun i => (e.symm (t, rest)) i = ∅)).card =
        (univ.filter (fun i => rest i = ∅)).card + (if t = ∅ then 1 else 0) := by
    intro rest
    have hne : ∀ i : {i // i ≠ j}, (e.symm (t, rest)) i.1 = rest i := by
      intro i
      simp [e, Equiv.piSplitAt, i.2]
    calc (univ.filter (fun i => (e.symm (t, rest)) i = ∅)).card
        = ∑ i, (if (e.symm (t, rest)) i = ∅ then (1 : ℕ) else 0) := Finset.card_filter _ _
      _ = (∑ i : {i // i ≠ j}, (if rest i = ∅ then (1 : ℕ) else 0)) +
            (if t = ∅ then (1 : ℕ) else 0) := by
          rw [← sum_subtype_ne_add (fun i => if (e.symm (t, rest)) i = ∅ then (1 : ℕ) else 0),
            happly rest]
          congr 1
          apply sum_congr rfl
          intro i _
          rw [hne i]
      _ = (univ.filter (fun i => rest i = ∅)).card + (if t = ∅ then 1 else 0) := by
          rw [Finset.card_filter]
  rw [← Finset.sum_filter]
  have hfilter : univ.filter (fun rest : ∀ i : {i // i ≠ j}, Finset (Fin w) =>
        (univ.filter (fun i => (e.symm (t, rest)) i = ∅)).card = κv)
      = univ.filter (fun rest : ∀ i : {i // i ≠ j}, Finset (Fin w) =>
        (univ.filter (fun i => rest i = ∅)).card + (if t = ∅ then 1 else 0) = κv) :=
    Finset.filter_congr (fun rest _ => by rw [hcount rest])
  rw [hfilter]
  simp_rw [happly]
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem softFiber_card_filter_lt {n κv : ℕ} (hκ : κv ≤ n) :
    (univ.filter (fun i : Fin n => i.val < κv)).card = κv := by
  rw [← Fintype.card_subtype]
  have e : {i : Fin n // i.val < κv} ≃ Fin κv :=
    { toFun := fun i => ⟨i.1.val, i.2⟩
      invFun := fun i => ⟨Fin.castLE hκ i, i.isLt⟩
      left_inv := fun i => Subtype.ext (Fin.ext rfl)
      right_inv := fun i => Fin.ext rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

theorem softBundleEmptyCount_choice {n w κv : ℕ} (hκ : κv ≤ n) (hw : 0 < w) :
    ∃ f : Fin n → Finset (Fin w), (univ.filter (fun i => f i = ∅)).card = κv := by
  refine ⟨fun i => if i.val < κv then ∅ else {⟨0, hw⟩}, ?_⟩
  have hset : univ.filter (fun i : Fin n => (if i.val < κv then (∅ : Finset (Fin w))
      else {⟨0, hw⟩}) = ∅) = univ.filter (fun i : Fin n => i.val < κv) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    by_cases hi : i.val < κv
    · rw [ite_eq_left hi]
      simp [hi]
    · rw [ite_eq_right hi]
      simp [hi, Finset.singleton_ne_empty]
  rw [hset, softFiber_card_filter_lt hκ]

theorem softFiber_coord2_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}
    (j k : ι) (hjk : k ≠ j) (κv : ℕ) (F G : Finset (Fin w) → ℝ) :
    (∑ f ∈ univ.filter (fun f : ι → Finset (Fin w) =>
        (univ.filter (fun i => f i = ∅)).card = κv), F (f j) * G (f k))
    = ∑ tj, ∑ tk, F tj * G tk *
        ((univ.filter (fun rest2 : ∀ i : {i : {x // x ≠ j} // i ≠ ⟨k, hjk⟩},
            Finset (Fin w) =>
          (univ.filter (fun i => rest2 i = ∅)).card +
            ((if tj = ∅ then 1 else 0) + (if tk = ∅ then 1 else 0)) = κv)).card : ℝ) := by
  classical
  set e := Equiv.piSplitAt j (fun _ : ι => Finset (Fin w)) with he
  have hstep1 : (∑ f ∈ univ.filter (fun f : ι → Finset (Fin w) =>
        (univ.filter (fun i => f i = ∅)).card = κv), F (f j) * G (f k))
      = ∑ tj, F tj * ∑ rest ∈ univ.filter
          (fun rest : ∀ i : {i // i ≠ j}, Finset (Fin w) =>
            (univ.filter (fun i => rest i = ∅)).card +
              (if tj = ∅ then 1 else 0) = κv), G (rest ⟨k, hjk⟩) := by
    rw [Finset.sum_filter]
    have hsum := Fintype.sum_equiv e
      (fun f => if (univ.filter (fun i => f i = ∅)).card = κv then F (f j) * G (f k) else 0)
      (fun p => if (univ.filter (fun i => (e.symm p) i = ∅)).card = κv
        then F ((e.symm p) j) * G ((e.symm p) k) else 0)
      (fun f => by rw [Equiv.symm_apply_apply])
    rw [hsum, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro tj _
    have happly : ∀ rest : ∀ i : {i // i ≠ j}, Finset (Fin w), (e.symm (tj, rest)) j = tj := by
      intro rest
      simp [e, Equiv.piSplitAt]
    have happlyk : ∀ rest : ∀ i : {i // i ≠ j}, Finset (Fin w),
        (e.symm (tj, rest)) k = rest ⟨k, hjk⟩ := by
      intro rest
      simp [e, Equiv.piSplitAt, hjk]
    have hcount : ∀ rest : ∀ i : {i // i ≠ j}, Finset (Fin w),
        (univ.filter (fun i => (e.symm (tj, rest)) i = ∅)).card =
          (univ.filter (fun i => rest i = ∅)).card + (if tj = ∅ then 1 else 0) := by
      intro rest
      have hne : ∀ i : {i // i ≠ j}, (e.symm (tj, rest)) i.1 = rest i := by
        intro i
        simp [e, Equiv.piSplitAt, i.2]
      calc (univ.filter (fun i => (e.symm (tj, rest)) i = ∅)).card
          = ∑ i, (if (e.symm (tj, rest)) i = ∅ then (1 : ℕ) else 0) := Finset.card_filter _ _
        _ = (∑ i : {i // i ≠ j}, (if rest i = ∅ then (1 : ℕ) else 0)) +
              (if tj = ∅ then (1 : ℕ) else 0) := by
            rw [← sum_subtype_ne_add
              (fun i => if (e.symm (tj, rest)) i = ∅ then (1 : ℕ) else 0), happly rest]
            congr 1
            apply sum_congr rfl
            intro i _
            rw [hne i]
        _ = (univ.filter (fun i => rest i = ∅)).card + (if tj = ∅ then 1 else 0) := by
            rw [Finset.card_filter]
    rw [← Finset.sum_filter]
    have hfilter : univ.filter (fun rest : ∀ i : {i // i ≠ j}, Finset (Fin w) =>
          (univ.filter (fun i => (e.symm (tj, rest)) i = ∅)).card = κv)
        = univ.filter (fun rest : ∀ i : {i // i ≠ j}, Finset (Fin w) =>
          (univ.filter (fun i => rest i = ∅)).card + (if tj = ∅ then 1 else 0) = κv) :=
      Finset.filter_congr (fun rest _ => by rw [hcount rest])
    rw [hfilter]
    simp_rw [happly, happlyk]
    rw [← Finset.mul_sum]
  rw [hstep1]
  apply sum_congr rfl
  intro tj _
  by_cases hej : (if tj = ∅ then (1 : ℕ) else 0) ≤ κv
  · have hfilter : univ.filter
        (fun rest : ∀ i : {i // i ≠ j}, Finset (Fin w) =>
          (univ.filter (fun i => rest i = ∅)).card + (if tj = ∅ then 1 else 0) = κv)
      = univ.filter (fun rest : ∀ i : {i // i ≠ j}, Finset (Fin w) =>
          (univ.filter (fun i => rest i = ∅)).card = κv - (if tj = ∅ then 1 else 0)) := by
      apply Finset.filter_congr
      intro rest _
      omega
    have hA := softFiber_coord_sum (ι := {x // x ≠ j}) ⟨k, hjk⟩
      (κv - (if tj = ∅ then 1 else 0)) G
    rw [hfilter, hA, Finset.mul_sum]
    apply sum_congr rfl
    intro tk _
    have hcard : ((univ.filter (fun rest2 : ∀ i : {i : {x // x ≠ j} // i ≠ ⟨k, hjk⟩},
          Finset (Fin w) =>
        (univ.filter (fun i => rest2 i = ∅)).card + (if tk = ∅ then 1 else 0) =
          κv - (if tj = ∅ then 1 else 0))).card : ℝ) =
        ((univ.filter (fun rest2 : ∀ i : {i : {x // x ≠ j} // i ≠ ⟨k, hjk⟩},
          Finset (Fin w) =>
        (univ.filter (fun i => rest2 i = ∅)).card +
          ((if tj = ∅ then 1 else 0) + (if tk = ∅ then 1 else 0)) = κv)).card : ℝ) := by
      congr 1
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro rest2 _
      omega
    rw [hcard]
    ring
  · have hee : (if tj = ∅ then (1 : ℕ) else 0) = 1 := by
      by_cases ht : tj = ∅
      · rw [ite_eq_left ht]
      · rw [ite_eq_right ht] at hej
        simp at hej
    have hκ : κv = 0 := by omega
    have hnull : ∀ tk : Finset (Fin w),
        ((univ.filter (fun rest2 : ∀ i : {i : {x // x ≠ j} // i ≠ ⟨k, hjk⟩},
            Finset (Fin w) =>
          (univ.filter (fun i => rest2 i = ∅)).card +
            ((if tj = ∅ then 1 else 0) + (if tk = ∅ then 1 else 0)) = κv)).card : ℝ) = 0 := by
      intro tk
      rw [Finset.filter_false_of_mem (fun rest2 _ => by omega), Finset.card_empty]
      simp
    have hRHS : (∑ tk, F tj * G tk *
        ((univ.filter (fun rest2 : ∀ i : {i : {x // x ≠ j} // i ≠ ⟨k, hjk⟩},
            Finset (Fin w) =>
          (univ.filter (fun i => rest2 i = ∅)).card +
            ((if tj = ∅ then 1 else 0) + (if tk = ∅ then 1 else 0)) = κv)).card : ℝ)) = 0 :=
      Finset.sum_eq_zero (fun tk _ => by rw [hnull tk]; simp)
    have hinner0 : (∑ rest ∈ univ.filter
        (fun rest : ∀ i : {i // i ≠ j}, Finset (Fin w) =>
          (univ.filter (fun i => rest i = ∅)).card +
            (if tj = ∅ then 1 else 0) = κv), G (rest ⟨k, hjk⟩)) = 0 := by
      rw [Finset.filter_false_of_mem (fun rest _ => by omega)]
      simp
    rw [hinner0, mul_zero, hRHS]

noncomputable def softRestCard (w : ℕ) {n : ℕ} (κv : ℕ) (j : Fin n) (e : ℕ) : ℝ :=
  ((univ.filter (fun rest : ∀ i : {i // i ≠ j}, Finset (Fin w) =>
    (univ.filter (fun i => rest i = ∅)).card + e = κv)).card : ℝ)

theorem softFiber_coord_sum' {n w : ℕ}
    (j : Fin n) (κv : ℕ) (F : Finset (Fin w) → ℝ) :
    (∑ f ∈ univ.filter (fun f : Fin n → Finset (Fin w) =>
        (univ.filter (fun i => f i = ∅)).card = κv), F (f j))
    = ∑ t, F t * softRestCard w κv j (if t = ∅ then 1 else 0) :=
  softFiber_coord_sum j κv F

theorem softEmptyCard_reindex {α β : Type*} [Fintype α] [Fintype β] {w : ℕ}
    (e : α ≃ β) (f : β → Finset (Fin w)) :
    (univ.filter (fun i => f (e i) = ∅)).card = (univ.filter (fun i => f i = ∅)).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp e (fun i => if f i = ∅ then (1 : ℕ) else 0)

theorem softRestCard_eq {n : ℕ} (w : ℕ) (κv : ℕ) (i1 i2 : Fin n) (e : ℕ) :
    softRestCard w κv i1 e = softRestCard w κv i2 e := by
  by_cases h12 : i1 = i2
  · subst h12
    rfl
  · have hiff : ∀ x : Fin n, x ≠ i1 ↔ Equiv.swap i1 i2 x ≠ i2 := by
      intro x
      by_cases h1 : x = i1
      · subst h1
        simp [Equiv.swap_apply_left]
      · by_cases h2 : x = i2
        · subst h2
          simp only [Equiv.swap_apply_right]
          exact ⟨fun _ => h12, fun _ => h1⟩
        · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
    set esub : {x // x ≠ i1} ≃ {x // x ≠ i2} := Equiv.subtypeEquiv (Equiv.swap i1 i2) hiff with hesub
    have hcond : ∀ rest : ∀ i : {i // i ≠ i1}, Finset (Fin w),
        ((univ.filter (fun i => rest i = ∅)).card + e = κv) ↔
        ((univ.filter (fun i =>
            (Equiv.piCongrLeft (fun _ : {x // x ≠ i2} => Finset (Fin w)) esub) rest i = ∅)).card +
          e = κv) := by
      intro rest
      have hrw : ∀ b : {x // x ≠ i2},
          (Equiv.piCongrLeft (fun _ : {x // x ≠ i2} => Finset (Fin w)) esub) rest b =
            rest (esub.symm b) := by
        intro b
        simp [Equiv.piCongrLeft_apply]
      simp_rw [hrw]
      rw [softEmptyCard_reindex esub.symm rest]
    unfold softRestCard
    congr 1
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv
      (Equiv.piCongrLeft (fun _ : {x // x ≠ i2} => Finset (Fin w)) esub) hcond)

theorem softSum_split_empty {β : Type*} [Fintype β] [DecidableEq β] (z : β)
    (F : β → ℝ) (a b : ℝ) :
    (∑ t, F t * (if t = z then a else b)) =
      F z * a + b * ∑ t ∈ univ.filter (fun t => t ≠ z), F t := by
  rw [← Finset.add_sum_erase univ (fun t => F t * (if t = z then a else b)) (mem_univ z),
    ← Finset.filter_ne', ite_eq_left rfl]
  congr 1
  have hterm : (∑ t ∈ univ.filter (fun t => t ≠ z), F t * (if t = z then a else b)) =
      ∑ t ∈ univ.filter (fun t => t ≠ z), F t * b := by
    apply sum_congr rfl
    intro t ht
    rw [ite_eq_right (mem_filter.mp ht).2]
  rw [hterm, ← Finset.sum_mul, mul_comm]

theorem softSum_filter_card_eq (w : ℕ) (hw : 0 < w) :
    (∑ t ∈ (univ : Finset (Finset (Fin w))).filter Finset.Nonempty, ((t.card : ℝ))) =
      ((2 : ℝ)^w - 1) * softNonemptyMean w := by
  have h2ne : ((2 : ℝ)^w - 1) ≠ 0 :=
    ne_of_gt (by have h := one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hw.ne'; linarith)
  unfold softNonemptyMean countMean
  rw [softNonempty_filter_card, mul_comm ((2 : ℝ)^w - 1) _, div_mul_cancel₀ _ h2ne]

theorem softFiber_pair_identity {n w : ℕ} (κv : ℕ) (j0 : Fin n) :
    (n : ℝ) * (((2 : ℝ)^w - 1) * softRestCard w κv j0 0) =
      ((n : ℝ) - κv) *
        ((univ.filter (fun f : Fin n → Finset (Fin w) =>
          (univ.filter (fun i => f i = ∅)).card = κv)).card : ℝ) := by
  classical
  set Fκ := univ.filter (fun f : Fin n → Finset (Fin w) =>
    (univ.filter (fun i => f i = ∅)).card = κv) with hFκ
  have hfilter : (univ.filter (fun t : Finset (Fin w) => t ≠ ∅)) =
      univ.filter Finset.Nonempty := by
    ext t
    simp [Finset.nonempty_iff_ne_empty]
  have hper : ∀ i : Fin n, (∑ f ∈ Fκ, if f i = ∅ then (0 : ℝ) else 1) =
      ((2 : ℝ)^w - 1) * softRestCard w κv i 0 := by
    intro i
    rw [softFiber_coord_sum' i κv (fun t => if t = ∅ then (0 : ℝ) else 1)]
    rw [show (∑ t, (if t = ∅ then (0 : ℝ) else 1) *
          softRestCard w κv i (if t = ∅ then 1 else 0)) =
        ∑ t, (if t = ∅ then (0 : ℝ) else 1) *
          (if t = ∅ then softRestCard w κv i 1 else softRestCard w κv i 0) from
        sum_congr rfl (fun t _ => by by_cases ht : t = ∅ <;> simp [ht])]
    rw [softSum_split_empty ∅ (fun t => if t = ∅ then (0 : ℝ) else 1)
      (softRestCard w κv i 1) (softRestCard w κv i 0)]
    simp only [ite_true, zero_mul, zero_add]
    rw [hfilter]
    rw [Finset.sum_congr rfl (fun t (ht : t ∈ univ.filter Finset.Nonempty) => by
      have htne : t ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (mem_filter.mp ht).2
      rw [ite_eq_right htne])]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, softNonempty_filter_card, mul_comm]
  have hrow : ∀ f ∈ Fκ, (∑ i, if f i = ∅ then (0 : ℝ) else 1) = ((n : ℝ) - κv) := by
    intro f hf
    have hfκ : (univ.filter (fun i => f i = ∅)).card = κv := (mem_filter.mp hf).2
    have h1 : (∑ i, if f i = ∅ then (0 : ℝ) else 1) =
        ((univ.filter (fun i => ¬f i = ∅)).card : ℝ) := by
      rw [← Finset.sum_boole]
      apply sum_congr rfl
      intro i _
      by_cases hi : f i = ∅ <;> simp [hi]
    have h2n := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (p := fun i => f i = ∅)
    rw [hfκ, Finset.card_univ, Fintype.card_fin] at h2n
    have h2 : (κv : ℝ) + ((univ.filter (fun i => ¬f i = ∅)).card : ℝ) = (n : ℝ) := by
      exact_mod_cast h2n
    rw [h1]
    linarith
  calc (n : ℝ) * (((2 : ℝ)^w - 1) * softRestCard w κv j0 0)
      = ∑ _i : Fin n, (((2 : ℝ)^w - 1) * softRestCard w κv j0 0) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ i, ∑ f ∈ Fκ, if f i = ∅ then (0 : ℝ) else 1 := by
        apply sum_congr rfl
        intro i _
        rw [hper i, softRestCard_eq w κv i j0 0]
    _ = ∑ f ∈ Fκ, ∑ i, if f i = ∅ then (0 : ℝ) else 1 := Finset.sum_comm
    _ = ∑ _f ∈ Fκ, ((n : ℝ) - κv) := Finset.sum_congr rfl hrow
    _ = ((n : ℝ) - κv) * ((Fκ).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem countMean_sum_univ {α ι : Type*} [Fintype ι] (s : Finset α) (h : ι → α → ℝ) :
    countMean s (fun x => ∑ j, h j x) = ∑ j, countMean s (h j) := by
  unfold countMean
  rw [Finset.sum_comm, Finset.sum_div]

theorem softBlockFiber_coord_mean {n w : ℕ} (hb : Prop) [Decidable hb] (κv : ℕ)
    (hw : 0 < w) (hκ : κv ≤ n) (j : Fin n) :
    countMean (univ.filter (fun f : Fin n → Finset (Fin w) =>
        (univ.filter (fun i => f i = ∅)).card = κv))
      (fun f => if hb ∧ f j = ∅ then softNonemptyMean w else ((f j).card : ℝ))
    = if hb then softNonemptyMean w else (((n : ℝ) - κv) / (n : ℝ)) * softNonemptyMean w := by
  classical
  set Fκ := univ.filter (fun f : Fin n → Finset (Fin w) =>
    (univ.filter (fun i => f i = ∅)).card = κv) with hFκ
  set NN0 := softRestCard w κv j 0 with hNN0
  set NN1 := softRestCard w κv j 1 with hNN1
  have hfilter : (univ.filter (fun t : Finset (Fin w) => t ≠ ∅)) =
      univ.filter Finset.Nonempty := by
    ext t
    simp [Finset.nonempty_iff_ne_empty]
  have hcardpos : ((Fκ).card : ℝ) ≠ 0 := by
    obtain ⟨f0, hf0⟩ := softBundleEmptyCount_choice hκ hw
    have hpos : 0 < Fκ.card := card_pos.mpr ⟨f0, mem_filter.mpr ⟨mem_univ _, hf0⟩⟩
    exact_mod_cast hpos.ne'
  have hmvsum := softSum_filter_card_eq w hw
  have hsumg : (∑ f ∈ Fκ, if hb ∧ f j = ∅ then softNonemptyMean w else ((f j).card : ℝ))
      = NN1 * (if hb then softNonemptyMean w else 0) +
        NN0 * (((2 : ℝ)^w - 1) * softNonemptyMean w) := by
    rw [softFiber_coord_sum' j κv
      (fun t => if hb ∧ t = ∅ then softNonemptyMean w else ((t.card : ℝ)))]
    rw [show (∑ t : Finset (Fin w), (if hb ∧ t = ∅ then softNonemptyMean w else ((t.card : ℝ))) *
          softRestCard w κv j (if t = ∅ then 1 else 0)) =
        ∑ t : Finset (Fin w), (if hb ∧ t = ∅ then softNonemptyMean w else ((t.card : ℝ))) *
          (if t = ∅ then NN1 else NN0) from
        sum_congr rfl (fun t _ => by by_cases ht : t = ∅ <;> simp [ht, ← hNN0, ← hNN1])]
    rw [softSum_split_empty ∅
      (fun t : Finset (Fin w) => if hb ∧ t = ∅ then softNonemptyMean w else ((t.card : ℝ))) NN1 NN0]
    congr 1
    · by_cases hbv : hb
      · simp [hbv, mul_comm]
      · simp [hbv]
    · congr 1
      rw [hfilter, ← hmvsum]
      apply sum_congr rfl
      intro t ht
      have htne : t ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (mem_filter.mp ht).2
      rw [ite_eq_right (fun h => htne h.2)]
  have hcardf : ((Fκ).card : ℝ) = NN1 + ((2 : ℝ)^w - 1) * NN0 := by
    have h1 : (∑ _f ∈ Fκ, (1 : ℝ)) = ((Fκ).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← h1, softFiber_coord_sum' j κv (fun _ => (1 : ℝ))]
    rw [show (∑ t : Finset (Fin w), (1 : ℝ) * softRestCard w κv j (if t = ∅ then 1 else 0)) =
        ∑ t : Finset (Fin w), (1 : ℝ) * (if t = ∅ then NN1 else NN0) from
        sum_congr rfl (fun t _ => by by_cases ht : t = ∅ <;> simp [ht, ← hNN0, ← hNN1])]
    rw [softSum_split_empty ∅ (fun _ => (1 : ℝ)) NN1 NN0]
    simp only [one_mul]
    rw [hfilter, Finset.sum_const, nsmul_eq_mul, mul_one, softNonempty_filter_card,
      mul_comm]
  unfold countMean
  rw [hsumg]
  by_cases hbv : hb
  · rw [ite_eq_left hbv, ite_eq_left hbv, div_eq_iff hcardpos, hcardf]
    ring
  · rw [ite_eq_right hbv, ite_eq_right hbv]
    simp only [mul_zero, zero_add]
    have hn0 : (n : ℝ) ≠ 0 := by
      have : 0 < n := by have h := j.isLt; omega
      exact_mod_cast this.ne'
    have hpair := softFiber_pair_identity (w := w) κv j
    rw [← hNN0] at hpair
    have hpair2 := congrArg (· * softNonemptyMean w) hpair
    rw [div_mul_eq_mul_div]
    field_simp [hn0, hcardpos]
    nlinarith [hpair2]

theorem softBlockFiber_mean {n w : ℕ} (hb : Prop) [Decidable hb] (κv : ℕ)
    (hw : 0 < w) (hκ : κv ≤ n) :
    countMean (univ.filter (fun f : Fin n → Finset (Fin w) =>
        (univ.filter (fun i => f i = ∅)).card = κv))
      (fun f => ∑ j, if hb ∧ f j = ∅ then softNonemptyMean w else ((f j).card : ℝ))
    = if hb then (n : ℝ) * softNonemptyMean w else ((n : ℝ) - κv) * softNonemptyMean w := by
  classical
  rw [countMean_sum_univ]
  by_cases hbv : hb
  · rw [ite_eq_left hbv]
    rw [Finset.sum_congr rfl (fun j _ => by
      rw [softBlockFiber_coord_mean hb κv hw hκ j, ite_eq_left hbv])]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · rw [ite_eq_right hbv]
    by_cases hn : n = 0
    · subst hn
      have hκ0 : κv = 0 := Nat.le_zero.mp hκ
      simp [hκ0]
    · have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      rw [Finset.sum_congr rfl (fun j _ => by
        rw [softBlockFiber_coord_mean hb κv hw hκ j, ite_eq_right hbv])]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

theorem softBlockFiber_moment_le {n w : ℕ} (hb : Prop) [Decidable hb] (κv : ℕ)
    (hw : 0 < w) (hκ : κv ≤ n) :
    countSecondMoment (univ.filter (fun f : Fin n → Finset (Fin w) =>
        (univ.filter (fun i => f i = ∅)).card = κv))
      (fun f => ∑ j, if hb ∧ f j = ∅ then softNonemptyMean w else ((f j).card : ℝ))
      (if hb then (n : ℝ) * softNonemptyMean w else ((n : ℝ) - κv) * softNonemptyMean w)
    ≤ (n : ℝ) * ((w : ℝ) + 2) := by
  classical
  set Fκ := univ.filter (fun f : Fin n → Finset (Fin w) =>
    (univ.filter (fun i => f i = ∅)).card = κv) with hFκ
  set mv := softNonemptyMean w with hmv
  set gg : Finset (Fin w) → ℝ :=
    fun t => if hb ∧ t = ∅ then mv else ((t.card : ℝ)) with hg
  set ee : Finset (Fin w) → ℝ :=
    fun t => if t = ∅ then (if hb then mv else 0) else mv with he
  set hh : Finset (Fin w) → ℝ := fun t => gg t - ee t with hhh
  have hfilter : (univ.filter (fun t : Finset (Fin w) => t ≠ ∅)) =
      univ.filter Finset.Nonempty := by
    ext t
    simp [Finset.nonempty_iff_ne_empty]
  have hcardpos : ((Fκ).card : ℝ) ≠ 0 := by
    obtain ⟨f0, hf0⟩ := softBundleEmptyCount_choice hκ hw
    have hpos : 0 < Fκ.card := card_pos.mpr ⟨f0, mem_filter.mpr ⟨mem_univ _, hf0⟩⟩
    exact_mod_cast hpos.ne'
  have hcardf : ∀ j : Fin n, ((Fκ).card : ℝ) =
      softRestCard w κv j 1 + ((2 : ℝ)^w - 1) * softRestCard w κv j 0 := by
    intro j
    have h1 : (∑ _f ∈ Fκ, (1 : ℝ)) = ((Fκ).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← h1, softFiber_coord_sum' j κv (fun _ => (1 : ℝ))]
    rw [show (∑ t : Finset (Fin w), (1 : ℝ) * softRestCard w κv j (if t = ∅ then 1 else 0)) =
        ∑ t : Finset (Fin w), (1 : ℝ) *
          (if t = ∅ then softRestCard w κv j 1 else softRestCard w κv j 0) from
        sum_congr rfl (fun t _ => by by_cases ht : t = ∅ <;> simp [ht])]
    rw [softSum_split_empty ∅ (fun _ => (1 : ℝ)) (softRestCard w κv j 1)
      (softRestCard w κv j 0)]
    simp only [one_mul]
    rw [hfilter, Finset.sum_const, nsmul_eq_mul, mul_one, softNonempty_filter_card,
      mul_comm]
  have hNNnn : ∀ (j : Fin n) (e : ℕ), 0 ≤ softRestCard w κv j e := by
    intro j e
    unfold softRestCard
    exact Nat.cast_nonneg _
  have h_h0 : hh ∅ = 0 := by
    by_cases hbv : hb <;> simp [hhh, hg, he, hbv]
  have hsum_h : ∀ a : ℕ,
      (∑ t ∈ univ.filter (fun t : Finset (Fin w) => (if t = ∅ then 1 else 0) = a), hh t) = 0 := by
    intro a
    by_cases ha0 : a = 0
    · subst ha0
      have hfilt : univ.filter (fun t : Finset (Fin w) => (if t = ∅ then (1 : ℕ) else 0) = 0) =
          univ.filter Finset.Nonempty := by
        ext t
        simp only [mem_filter, mem_univ, true_and, Finset.nonempty_iff_ne_empty]
        by_cases ht : t = ∅ <;> simp [ht]
      rw [hfilt]
      have hterm : ∀ t ∈ univ.filter Finset.Nonempty, hh t = ((t.card : ℝ)) - mv := by
        intro t ht
        have htne : t ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (mem_filter.mp ht).2
        simp only [hhh, hg, he]
        rw [ite_eq_right (fun h => htne h.2), ite_eq_right htne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, softNonempty_filter_card, softSum_filter_card_eq w hw, ← hmv]
      exact sub_self _
    · apply sum_eq_zero
      intro t ht
      have ht2 : (if t = ∅ then (1 : ℕ) else 0) = a := (mem_filter.mp ht).2
      have ht0 : t = ∅ := by
        by_contra hne
        rw [ite_eq_right hne] at ht2
        exact ha0 ht2.symm
      rw [ht0]
      exact h_h0
  have hsum_sq : (∑ t ∈ (univ : Finset (Finset (Fin w))).filter Finset.Nonempty,
        (((t.card : ℝ)) - mv)^2) ≤ ((2 : ℝ)^w - 1) * ((w : ℝ) + 2) := by
    have hCM := softNonempty_secondMoment_le w hw
    have hcardne : ((univ.filter Finset.Nonempty : Finset (Finset (Fin w))).card : ℝ) ≠ 0 := by
      rw [softNonempty_filter_card]
      have h2 : (1 : ℝ) < (2 : ℝ)^w := one_lt_pow₀ (by norm_num) hw.ne'
      exact ne_of_gt (by linarith)
    have hsum_eq : (∑ t ∈ (univ : Finset (Finset (Fin w))).filter Finset.Nonempty,
          (((t.card : ℝ)) - mv)^2) =
        ((univ.filter Finset.Nonempty : Finset (Finset (Fin w))).card : ℝ) *
          countSecondMoment (univ.filter Finset.Nonempty)
            (fun t : Finset (Fin w) => (t.card : ℝ)) mv := by
      rw [countSecondMoment, countMean,
        mul_comm (((univ.filter Finset.Nonempty : Finset (Finset (Fin w))).card : ℝ)) _,
        div_mul_cancel₀ _ hcardne]
    rw [hsum_eq, softNonempty_filter_card]
    exact mul_le_mul_of_nonneg_left hCM (by
      have h2 : (1 : ℝ) ≤ (2 : ℝ)^w := one_le_pow₀ (by norm_num)
      linarith)
  have hdiag : ∀ j : Fin n, countMean Fκ (fun f => (hh (f j))^2) ≤ (w : ℝ) + 2 := by
    intro j
    rw [countMean, div_le_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _) hcardpos.symm)]
    have hsumj : (∑ f ∈ Fκ, (hh (f j))^2) =
        softRestCard w κv j 0 *
          ∑ t ∈ (univ : Finset (Finset (Fin w))).filter Finset.Nonempty,
            (((t.card : ℝ)) - mv)^2 := by
      rw [softFiber_coord_sum' j κv (fun t => (hh t)^2)]
      rw [show (∑ t : Finset (Fin w), (hh t)^2 *
            softRestCard w κv j (if t = ∅ then 1 else 0)) =
          ∑ t : Finset (Fin w), (hh t)^2 *
            (if t = ∅ then softRestCard w κv j 1 else softRestCard w κv j 0) from
          sum_congr rfl (fun t _ => by by_cases ht : t = ∅ <;> simp [ht])]
      rw [softSum_split_empty ∅ (fun t => (hh t)^2) (softRestCard w κv j 1)
        (softRestCard w κv j 0), h_h0, hfilter]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add]
      rw [Finset.mul_sum, Finset.mul_sum]
      apply sum_congr rfl
      intro t ht
      have htne : t ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (mem_filter.mp ht).2
      have hht : hh t = ((t.card : ℝ)) - mv := by
        simp only [hhh, hg, he]
        rw [ite_eq_right (fun h => htne h.2), ite_eq_right htne]
      rw [hht]
    have hw2nn : (0 : ℝ) ≤ (w : ℝ) + 2 := by
      have := Nat.cast_nonneg (α := ℝ) w
      linarith
    calc (∑ f ∈ Fκ, (hh (f j))^2)
        = softRestCard w κv j 0 *
            ∑ t ∈ (univ : Finset (Finset (Fin w))).filter Finset.Nonempty,
              (((t.card : ℝ)) - mv)^2 := hsumj
      _ ≤ softRestCard w κv j 0 * (((2 : ℝ)^w - 1) * ((w : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hsum_sq (hNNnn j 0)
      _ ≤ ((w : ℝ) + 2) * ((Fκ).card : ℝ) := by
          rw [hcardf j]
          nlinarith [mul_nonneg (hNNnn j 1) hw2nn]
  have hcross : ∀ {j k : Fin n}, j ≠ k →
      countMean Fκ (fun f => hh (f j) * hh (f k)) = 0 := by
    intro j k hjk
    have hsum0 : (∑ f ∈ Fκ, hh (f j) * hh (f k)) = 0 := by
      rw [softFiber_coord2_sum j k (fun h => hjk h.symm) κv hh hh]
      have hmaps : ∀ t ∈ (univ : Finset (Finset (Fin w))),
          (if t = ∅ then (1 : ℕ) else 0) ∈ ({0, 1} : Finset ℕ) := by
        intro t _
        by_cases ht : t = ∅ <;> simp [ht]
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      apply sum_eq_zero
      intro a _
      apply sum_eq_zero
      intro tj htj
      have htj2 : (if tj = ∅ then (1 : ℕ) else 0) = a := (mem_filter.mp htj).2
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      apply Finset.sum_eq_zero
      intro b _
      have hfactor : (∑ tk ∈ univ.filter
            (fun t : Finset (Fin w) => (if t = ∅ then (1 : ℕ) else 0) = b),
          hh tj * hh tk *
            ((univ.filter (fun rest2 : ∀ i : {i : {x // x ≠ j} // i ≠ ⟨k, fun h => hjk h.symm⟩},
                Finset (Fin w) =>
              (univ.filter (fun i => rest2 i = ∅)).card +
                ((if tj = ∅ then 1 else 0) + (if tk = ∅ then 1 else 0)) = κv)).card : ℝ)) =
          (hh tj * ((univ.filter (fun rest2 : ∀ i : {i : {x // x ≠ j} // i ≠ ⟨k, fun h => hjk h.symm⟩},
                Finset (Fin w) =>
              (univ.filter (fun i => rest2 i = ∅)).card + (a + b) = κv)).card : ℝ)) *
            ∑ tk ∈ univ.filter (fun t : Finset (Fin w) => (if t = ∅ then (1 : ℕ) else 0) = b),
              hh tk := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro tk htk
        have htk2 : (if tk = ∅ then (1 : ℕ) else 0) = b := (mem_filter.mp htk).2
        rw [htj2, htk2]
        ring
      rw [hfactor, hsum_h b, mul_zero]
    unfold countMean
    rw [hsum0, zero_div]
  have hdecomp : ∀ f ∈ Fκ,
      (∑ j, if hb ∧ f j = ∅ then mv else ((f j).card : ℝ)) -
        (if hb then (n : ℝ) * mv else ((n : ℝ) - κv) * mv) = ∑ j, hh (f j) := by
    intro f hf
    have hfκ : (univ.filter (fun i => f i = ∅)).card = κv := (mem_filter.mp hf).2
    have hsum_e : (∑ j, ee (f j)) =
        (if hb then (n : ℝ) * mv else ((n : ℝ) - κv) * mv) := by
      by_cases hbv : hb
      · rw [ite_eq_left hbv]
        have heq : ∀ j : Fin n, ee (f j) = mv := by
          intro j
          by_cases hj : f j = ∅ <;> simp [he, hj, hbv]
        rw [Finset.sum_congr rfl (fun j _ => heq j), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      · rw [ite_eq_right hbv]
        have heq : ∀ j : Fin n, ee (f j) = mv * (if f j = ∅ then (0 : ℝ) else 1) := by
          intro j
          by_cases hj : f j = ∅ <;> simp [he, hj, hbv]
        have hindeq : (∑ j, if f j = ∅ then (0 : ℝ) else 1) = ((n : ℝ) - κv) := by
          have h1 : (∑ j, if f j = ∅ then (0 : ℝ) else 1) =
              ((univ.filter (fun i => ¬f i = ∅)).card : ℝ) := by
            rw [← Finset.sum_boole]
            apply sum_congr rfl
            intro i _
            by_cases hi : f i = ∅ <;> simp [hi]
          have h2n := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
            (p := fun i => f i = ∅)
          rw [hfκ, Finset.card_univ, Fintype.card_fin] at h2n
          have h2 : (κv : ℝ) + ((univ.filter (fun i => ¬f i = ∅)).card : ℝ) = (n : ℝ) := by
            exact_mod_cast h2n
          rw [h1]
          linarith
        rw [Finset.sum_congr rfl (fun j _ => heq j), ← Finset.mul_sum, hindeq, mul_comm]
    have hsum_g : (∑ j, gg (f j)) =
        ∑ j, if hb ∧ f j = ∅ then mv else ((f j).card : ℝ) := rfl
    rw [← hsum_g, ← hsum_e, ← Finset.sum_sub_distrib]
  have hCMeq : countSecondMoment Fκ
        (fun f => ∑ j, if hb ∧ f j = ∅ then mv else ((f j).card : ℝ))
        (if hb then (n : ℝ) * mv else ((n : ℝ) - κv) * mv) =
      countMean Fκ (fun f => (∑ j, hh (f j))^2) := by
    unfold countSecondMoment countMean
    congr 1
    apply sum_congr rfl
    intro f hf
    dsimp only
    rw [hdecomp f hf]
  rw [hCMeq]
  have hexpand : ∀ f : Fin n → Finset (Fin w),
      (∑ j, hh (f j))^2 = ∑ j, ∑ k, hh (f j) * hh (f k) := by
    intro f
    rw [pow_two, Finset.sum_mul_sum]
  have hexpand2 : (fun f : Fin n → Finset (Fin w) => (∑ j, hh (f j))^2) =
      (fun f : Fin n → Finset (Fin w) => ∑ j, ∑ k, hh (f j) * hh (f k)) := funext hexpand
  rw [hexpand2, countMean_sum_univ Fκ (fun j f => ∑ k, hh (f j) * hh (f k)),
    Finset.sum_congr rfl (fun j _ => countMean_sum_univ Fκ (fun k f => hh (f j) * hh (f k)))]
  refine (sum_le_sum (g := fun _ : Fin n => (w : ℝ) + 2) (fun j _ => ?_)).trans_eq ?_
  · rw [Finset.sum_eq_single j
      (fun b _ hb => hcross (fun h => hb h.symm))
      (fun h => (h (mem_univ j)).elim)]
    convert hdiag j using 2
    funext f
    rw [pow_two]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem countMean_subtype_filter {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] (f : α → ℝ) :
    countMean (univ : Finset {x // p x}) (fun u => f u.1) =
      countMean (univ.filter p) f := by
  classical
  have h1 : (∑ u : {x // p x}, f u.1) =
      ∑ u : {x // p x}, (if p u.1 then f u.1 else 0) :=
    Fintype.sum_congr _ _ (fun u => by rw [ite_eq_left u.2])
  have h2 : (∑ u : {x // ¬p x}, (if p u.1 then f u.1 else 0)) = 0 :=
    sum_eq_zero (fun u _ => ite_eq_right u.2)
  have h := Fintype.sum_subtype_add_sum_subtype (p := p)
    (f := fun x => if p x then f x else 0)
  unfold countMean
  rw [Finset.card_univ, Fintype.card_subtype, h1, Finset.sum_filter, ← h, h2, add_zero]

theorem countSecondMoment_subtype_filter {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] (f : α → ℝ) (μ : ℝ) :
    countSecondMoment (univ : Finset {x // p x}) (fun u => f u.1) μ =
      countSecondMoment (univ.filter p) f μ := by
  unfold countSecondMoment
  exact countMean_subtype_filter p (fun x => (f x - μ)^2)

noncomputable def softBlockCenter (B : Finset (Fin m ⊕ Fin m)) (v : Fin m ⊕ Fin m)
    (κv : ℕ) : ℝ :=
  if v ∈ B then (expanderBundleNumbers q r v : ℝ) * softNonemptyMean (expanderWidths m a b v)
  else ((expanderBundleNumbers q r v : ℝ) - κv) * softNonemptyMean (expanderWidths m a b v)

noncomputable def softCodeCenter (B : Finset (Fin m ⊕ Fin m))
    (u : ∀ v, Fin (expanderBundleNumbers q r v + 1)) : ℝ :=
  ∑ v, softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) B v (u v).val

noncomputable def softChCenter (B : Finset (Fin m ⊕ Fin m))
    (ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b)) : ℝ :=
  ∑ v, softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) B v (softEmptyCounts ch v)

theorem softWp_fiber_sum (X : Finset (Fin m ⊕ Fin m))
    (Φ : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b) → ℝ) :
    (∑ ch, softWp (E:=E) X ch * Φ ch) =
      ∑ u : ∀ v, Fin (expanderBundleNumbers q r v + 1),
        if (∀ v, 0 < (u v).val ↔ v ∈ X) then
          (1/2 : ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) *
            (∑ ch ∈ univ.filter (fun ch => ∀ v, softEmptyCounts ch v = (u v).val), Φ ch)
        else 0 := by
  classical
  set uVal : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b) →
      ∀ v, Fin (expanderBundleNumbers q r v + 1) :=
    fun ch v => ⟨softEmptyCounts ch v, Nat.lt_succ_of_le (softEmptyCounts_le ch v)⟩ with huVal
  have hfiber : ∀ ch, ∀ u : ∀ v, Fin (expanderBundleNumbers q r v + 1),
      (uVal ch = u) ↔ ∀ v, softEmptyCounts ch v = (u v).val := by
    intro ch u
    constructor
    · intro h v
      exact congrArg Fin.val (congrFun h v)
    · intro h
      funext v
      exact Fin.ext (h v)
  rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset
      (BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b))))
    (t := (univ : Finset (∀ v, Fin (expanderBundleNumbers q r v + 1))))
    (g := uVal) (fun ch _ => mem_univ _)]
  apply sum_congr rfl
  intro u _
  have hfilter : univ.filter (fun ch => uVal ch = u) =
      univ.filter (fun ch => ∀ v, softEmptyCounts ch v = (u v).val) :=
    Finset.filter_congr (fun ch _ => hfiber ch u)
  rw [hfilter]
  by_cases hpat : ∀ v, 0 < (u v).val ↔ v ∈ X
  · rw [ite_eq_left hpat]
    have hconst : ∀ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
        ch ∈ univ.filter (fun ch => ∀ v, softEmptyCounts ch v = (u v).val) →
        softWp (E:=E) X ch =
          (1/2 : ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) := by
      intro ch hch
      have hcounts : ∀ v, softEmptyCounts ch v = (u v).val := (mem_filter.mp hch).2
      have hstatus : softStatusOf ch = X := by
        ext v
        rw [← softStatusOf_pos_iff, hcounts v]
        exact hpat v
      unfold softWp
      rw [ite_eq_left hstatus, mul_one, ← Real.rpow_natCast, softForcedSet_card]
      congr 2
      apply sum_congr rfl
      intro e _
      rw [hcounts e.1, hcounts e.2]
    calc (∑ ch ∈ univ.filter (fun ch => ∀ v, softEmptyCounts ch v = (u v).val),
          softWp (E:=E) X ch * Φ ch)
        = ∑ ch ∈ univ.filter (fun ch => ∀ v, softEmptyCounts ch v = (u v).val),
            ((1/2 : ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ))) * Φ ch :=
          Finset.sum_congr rfl (fun ch hch => by rw [hconst ch hch])
      _ = ((1/2 : ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ))) *
            ∑ ch ∈ univ.filter (fun ch => ∀ v, softEmptyCounts ch v = (u v).val), Φ ch := by
          exact Eq.symm (Finset.mul_sum _ _ _)
  · rw [ite_eq_right hpat]
    apply sum_eq_zero
    intro ch hch
    have hcounts : ∀ v, softEmptyCounts ch v = (u v).val := (mem_filter.mp hch).2
    have hstatusne : softStatusOf ch ≠ X := by
      intro hEq
      apply hpat
      intro v
      rw [← hcounts v, softStatusOf_pos_iff, hEq]
    unfold softWp
    rw [ite_eq_right hstatusne]
    simp

theorem softFiber_mF_secondMoment (hw : ∀ v, 0 < expanderWidths m a b v)
    (B : Finset (Fin m ⊕ Fin m))
    (u : ∀ v, Fin (expanderBundleNumbers q r v + 1)) :
    (∑ ch ∈ univ.filter (fun ch : BlockBundlePick (expanderBundleNumbers q r)
        (expanderWidths m a b) => ∀ v, softEmptyCounts ch v = (u v).val),
      (softMF (q:=q) (r:=r) B ch - softCodeCenter (a:=a) (b:=b) (q:=q) (r:=r) B u)^2)
    ≤ (((univ.filter (fun ch : BlockBundlePick (expanderBundleNumbers q r)
        (expanderWidths m a b) => ∀ v, softEmptyCounts ch v = (u v).val)).card : ℝ)) *
      (∑ v, (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2)) := by
  classical
  set Fκ := univ.filter (fun ch : BlockBundlePick (expanderBundleNumbers q r)
    (expanderWidths m a b) => ∀ v, softEmptyCounts ch v = (u v).val) with hFκ
  have hNv : ∀ v, Nonempty {chv : ∀ j : Fin (expanderBundleNumbers q r v),
      Finset (Fin (expanderWidths m a b v)) // softBundleEmptyCount chv = (u v).val} := by
    intro v
    obtain ⟨f0, hf0⟩ := softBundleEmptyCount_choice (n := expanderBundleNumbers q r v)
      (w := expanderWidths m a b v) (κv := (u v).val)
      (by have h := (u v).isLt; omega) (hw v)
    exact ⟨⟨f0, hf0⟩⟩
  set emb : (∀ v, {chv : ∀ j : Fin (expanderBundleNumbers q r v),
      Finset (Fin (expanderWidths m a b v)) // softBundleEmptyCount chv = (u v).val}) ↪
      BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b) :=
    ⟨fun s v => (s v).1, fun s t h => funext (fun v => Subtype.ext (congrFun h v))⟩ with hemb
  have hmap : univ.map emb = Fκ := by
    ext ch
    simp only [mem_map, mem_univ, true_and, hFκ, mem_filter]
    constructor
    · rintro ⟨s, rfl⟩
      exact fun v => (s v).2
    · intro hch
      exact ⟨fun v => ⟨ch v, hch v⟩, rfl⟩
  have hμ : ∀ v, countMean univ
      (fun sv : {chv : ∀ j : Fin (expanderBundleNumbers q r v),
        Finset (Fin (expanderWidths m a b v)) // softBundleEmptyCount chv = (u v).val} =>
        softFilledMean (q:=q) (r:=r) B v sv.1) =
      softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) B v (u v).val := by
    intro v
    have hκ : (u v).val ≤ expanderBundleNumbers q r v := by
      have h := (u v).isLt
      omega
    have h1 := softBlockFiber_mean (v ∈ B) (u v).val (hw v) hκ
    have h2 := countMean_subtype_filter
      (p := fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
        Finset (Fin (expanderWidths m a b v)) => softBundleEmptyCount chv = (u v).val)
      (f := softFilledMean (q:=q) (r:=r) B v)
    rw [h2]
    unfold softBlockCenter
    exact h1
  have hprod := @countSecondMoment_uniform_product _ _ _ _ _ hNv
    (f := fun v (sv : {chv : ∀ j : Fin (expanderBundleNumbers q r v),
      Finset (Fin (expanderWidths m a b v)) // softBundleEmptyCount chv = (u v).val}) =>
      softFilledMean (q:=q) (r:=r) B v sv.1)
  dsimp only at hprod
  simp_rw [hμ] at hprod
  have hCMle : countSecondMoment univ
        (fun s : ∀ v, {chv : ∀ j : Fin (expanderBundleNumbers q r v),
          Finset (Fin (expanderWidths m a b v)) // softBundleEmptyCount chv = (u v).val} =>
          ∑ v, softFilledMean (q:=q) (r:=r) B v (s v).1)
        (∑ v, softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) B v (u v).val)
      ≤ ∑ v, (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2) := by
    rw [hprod]
    apply sum_le_sum
    intro v _
    have hκ : (u v).val ≤ expanderBundleNumbers q r v := by
      have h := (u v).isLt
      omega
    rw [countSecondMoment_subtype_filter]
    exact softBlockFiber_moment_le (v ∈ B) (u v).val (hw v) hκ
  by_cases hcard0 : Fκ.card = 0
  · have hFκ0 : Fκ = ∅ := Finset.card_eq_zero.mp hcard0
    rw [hFκ0]
    simp
  · have hcardne : ((Fκ).card : ℝ) ≠ 0 := by exact_mod_cast hcard0
    have hsum_eq : (∑ ch ∈ Fκ, (softMF (q:=q) (r:=r) B ch -
          softCodeCenter (a:=a) (b:=b) (q:=q) (r:=r) B u)^2) =
        ((Fκ).card : ℝ) * countSecondMoment Fκ
          (fun ch => softMF (q:=q) (r:=r) B ch)
          (softCodeCenter (a:=a) (b:=b) (q:=q) (r:=r) B u) := by
      unfold countSecondMoment countMean
      rw [mul_comm (((Fκ).card : ℝ)) _, div_mul_cancel₀ _ hcardne]
    rw [hsum_eq]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [← hmap, countSecondMoment_map]
    exact hCMle

theorem softMF_diag_le (hw : ∀ v, 0 < expanderWidths m a b v)
    (B : Finset (Fin m ⊕ Fin m)) (X : Finset (Fin m ⊕ Fin m)) :
    (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
      softWp (E:=E) X ch * (softMF (q:=q) (r:=r) B ch -
        softChCenter (a:=a) (b:=b) (q:=q) (r:=r) B ch)^2)
    ≤ (∑ v, (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2)) *
      (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
        softWp (E:=E) X ch) := by
  classical
  set S1 : ℝ := ∑ v, (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2)
    with hS1
  have hS1nn : 0 ≤ S1 := by
    apply sum_nonneg
    intro v _
    apply mul_nonneg (Nat.cast_nonneg _)
    have := Nat.cast_nonneg (α := ℝ) (expanderWidths m a b v)
    linarith
  have hG1 := softWp_fiber_sum (E:=E) X
    (Φ := fun ch => (softMF (q:=q) (r:=r) B ch -
      softChCenter (a:=a) (b:=b) (q:=q) (r:=r) B ch)^2)
  have hG1' := softWp_fiber_sum (E:=E) X
    (Φ := fun _ : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b) => (1 : ℝ))
  simp only [mul_one] at hG1'
  rw [hG1]
  calc (∑ u : ∀ v, Fin (expanderBundleNumbers q r v + 1),
        if (∀ v, 0 < (u v).val ↔ v ∈ X) then
          (1/2 : ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) *
            (∑ ch ∈ univ.filter (fun ch => ∀ v, softEmptyCounts ch v = (u v).val),
              (softMF (q:=q) (r:=r) B ch -
                softChCenter (a:=a) (b:=b) (q:=q) (r:=r) B ch)^2)
        else 0)
      ≤ ∑ u : ∀ v, Fin (expanderBundleNumbers q r v + 1),
          if (∀ v, 0 < (u v).val ↔ v ∈ X) then
            (1/2 : ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) *
              ((((univ.filter (fun ch : BlockBundlePick (expanderBundleNumbers q r)
                  (expanderWidths m a b) => ∀ v, softEmptyCounts ch v = (u v).val)).card : ℝ)) * S1)
          else 0 := by
        apply sum_le_sum
        intro u _
        by_cases hpat : ∀ v, 0 < (u v).val ↔ v ∈ X
        · rw [ite_eq_left hpat, ite_eq_left hpat]
          refine mul_le_mul_of_nonneg_left
            (a := (1/2 : ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)))
            ?_ (Real.rpow_nonneg (by norm_num) _)
          have hcent : ∀ ch ∈ univ.filter (fun ch : BlockBundlePick (expanderBundleNumbers q r)
                (expanderWidths m a b) => ∀ v, softEmptyCounts ch v = (u v).val),
              softChCenter (a:=a) (b:=b) (q:=q) (r:=r) B ch =
                softCodeCenter (a:=a) (b:=b) (q:=q) (r:=r) B u := by
            intro ch hch
            have hcounts : ∀ v, softEmptyCounts ch v = (u v).val := (mem_filter.mp hch).2
            unfold softChCenter softCodeCenter
            apply sum_congr rfl
            intro v _
            rw [hcounts v]
          rw [Finset.sum_congr rfl (fun ch hch => by rw [hcent ch hch])]
          exact softFiber_mF_secondMoment hw B u
        · rw [ite_eq_right hpat, ite_eq_right hpat]
    _ = S1 * (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
        softWp (E:=E) X ch) := by
        rw [hG1', Finset.mul_sum]
        apply sum_congr rfl
        intro u _
        by_cases hpat : ∀ v, 0 < (u v).val ↔ v ∈ X
        · rw [ite_eq_left hpat, ite_eq_left hpat, Finset.sum_const, nsmul_eq_mul]
          ring
        · rw [ite_eq_right hpat, ite_eq_right hpat, mul_zero]

theorem mem_defectsInStatus_iff {edges : Finset ((Fin m ⊕ Fin m) × (Fin m ⊕ Fin m))}
    {X : Finset (Fin m ⊕ Fin m)} {v : Fin m ⊕ Fin m} :
    v ∈ defectsInStatus edges X ↔
      ∃ e ∈ edges, e.1 ∈ X ∧ e.2 ∈ X ∧ (e.1 = v ∨ e.2 = v) := by
  simp only [defectsInStatus, defectVertices, internalEdges, Finset.mem_union,
    Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro (⟨e, ⟨he, h1, h2⟩, rfl⟩ | ⟨e, ⟨he, h1, h2⟩, rfl⟩)
    · exact ⟨e, he, h1, h2, Or.inl rfl⟩
    · exact ⟨e, he, h1, h2, Or.inr rfl⟩
  · rintro ⟨e, he, h1, h2, rfl | rfl⟩
    · exact Or.inl ⟨e, ⟨he, h1, h2⟩, rfl⟩
    · exact Or.inr ⟨e, ⟨he, h1, h2⟩, rfl⟩

theorem isolated_other_notMem {edges : Finset ((Fin m ⊕ Fin m) × (Fin m ⊕ Fin m))}
    {X : Finset (Fin m ⊕ Fin m)} {v : Fin m ⊕ Fin m}
    (hv : v ∈ isolatedBadBlocks edges X)
    {e : (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)} (he : e ∈ edges) (hinc : e.1 = v ∨ e.2 = v) :
    (e.1 = v → e.2 ∉ X) ∧ (e.2 = v → e.1 ∉ X) := by
  have hvX : v ∈ X := (mem_sdiff.mp hv).1
  have hnd : v ∉ defectsInStatus edges X := (mem_sdiff.mp hv).2
  constructor
  · intro h1 h2
    apply hnd
    rw [mem_defectsInStatus_iff]
    exact ⟨e, he, by rw [h1]; exact hvX, h2, Or.inl h1⟩
  · intro h2 h1
    apply hnd
    rw [mem_defectsInStatus_iff]
    exact ⟨e, he, h1, by rw [h2]; exact hvX, Or.inr h2⟩

theorem badBlockSelections_eq {n w : ℕ} :
    badBlockSelections n w =
      univ.filter (fun f : Fin n → Finset (Fin w) => 0 < softBundleEmptyCount f) := by
  have hκ0 : ∀ f : Fin n → Finset (Fin w),
      (softBundleEmptyCount f = 0 ↔ ∀ i, (f i).Nonempty) := by
    intro f
    unfold softBundleEmptyCount emptyBundleIndices
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro h i
      rw [Finset.nonempty_iff_ne_empty]
      intro hi
      exact h i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    · intro h i hi
      exact (Finset.nonempty_iff_ne_empty.mp (h i)) (Finset.mem_filter.mp hi).2
  ext f
  simp only [badBlockSelections, goodBlockSelections, Finset.mem_sdiff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro h
    rw [Nat.pos_iff_ne_zero]
    intro h0
    exact h ((hκ0 f).mp h0)
  · intro h hall
    have h0 : softBundleEmptyCount f = 0 := (hκ0 f).mpr hall
    omega

theorem softBlockFiber_card_real {n w k : ℕ} :
    (((univ.filter (fun f : Fin n → Finset (Fin w) =>
      softBundleEmptyCount f = k)).card : ℝ)) =
      (n.choose k : ℝ) * ((2:ℝ)^w - 1)^(n - k) := by
  have huniv : allBundleSelections n w = univ := by
    ext f
    simp
  have h1 : (univ.filter (fun f : Fin n → Finset (Fin w) =>
        softBundleEmptyCount f = k)) =
      (allBundleSelections n w).filter
        (fun f => (emptyBundleIndices f).card = k) := by
    rw [huniv]
    rfl
  rw [h1, card_selections_with_empty_count]
  have h2w : (1 : ℕ) ≤ 2^w := Nat.one_le_two_pow
  have hcast : (((2^w - 1 : ℕ)) : ℝ) = (2:ℝ)^w - 1 := by
    rw [Nat.cast_sub h2w, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [Nat.cast_mul, Nat.cast_pow, hcast]

theorem sum_emptyCount_eq_sum_fiber {n w : ℕ} (F : ℕ → ℝ) :
    (∑ f : Fin n → Finset (Fin w), F (softBundleEmptyCount f)) =
      ∑ k ∈ range (n+1), (((univ.filter (fun f : Fin n → Finset (Fin w) =>
        softBundleEmptyCount f = k)).card : ℝ)) * F k := by
  classical
  have hle : ∀ f : Fin n → Finset (Fin w), softBundleEmptyCount f ≤ n := by
    intro f
    unfold softBundleEmptyCount
    calc (emptyBundleIndices f).card ≤ (univ : Finset (Fin n)).card := card_le_univ _
      _ = n := by simp
  rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin n → Finset (Fin w))))
    (t := range (n+1)) (g := fun f => softBundleEmptyCount f)
    (fun f _ => mem_range.mpr (Nat.lt_succ_of_le (hle f)))]
  apply sum_congr rfl
  intro k _
  rw [Finset.sum_eq_card_nsmul (s := univ.filter (fun f : Fin n → Finset (Fin w) =>
      softBundleEmptyCount f = k)) (fun f hf => by rw [(mem_filter.mp hf).2])]
  simp [nsmul_eq_mul]

theorem sum_range_shift_two {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) (hn : 2 ≤ n)
    (h0 : f 0 = 0) (h1 : f 1 = 0) :
    (∑ k ∈ range (n+1), f k) = ∑ k ∈ range (n-1), f (k+2) := by
  have hnm : n - 1 + 1 = n := by omega
  rw [Finset.sum_range_succ', h0, add_zero]
  conv_lhs => rw [← hnm]
  rw [Finset.sum_range_succ', h1, add_zero]

theorem sum_range_choose_pow_mul (n : ℕ) (x : ℝ) :
    (∑ k ∈ range (n+1), (n.choose k : ℝ) * x^(n-k) * (k:ℝ)) = (n:ℝ) * (x+1)^(n-1) := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have hterm : ∀ k ∈ range n, (n.choose (k+1) : ℝ) * x^(n-(k+1)) * ((k+1 : ℕ):ℝ) =
        (n:ℝ) * (((n-1).choose k : ℝ) * x^((n-1)-k)) := by
      intro k hk
      have hk1 : n.choose (k+1) * (k+1) = n * (n-1).choose k := by
        have h := Nat.choose_mul (n := n) (k := k+1) (s := 1) (Nat.succ_pos k)
        rwa [Nat.choose_one_right, Nat.choose_one_right] at h
      have h2 : (n.choose (k+1) : ℝ) * ((k+1 : ℕ):ℝ) = (n:ℝ) * ((n-1).choose k : ℝ) := by
        exact_mod_cast hk1
      have hexp : n - (k+1) = (n-1) - k := by
        have hkn : k < n := mem_range.mp hk
        omega
      rw [hexp]
      calc (n.choose (k+1) : ℝ) * x^((n-1)-k) * ((k+1:ℕ):ℝ)
          = x^((n-1)-k) * ((n.choose (k+1):ℝ) * ((k+1:ℕ):ℝ)) := by ring
        _ = x^((n-1)-k) * ((n:ℝ) * ((n-1).choose k : ℝ)) := by rw [h2]
        _ = (n:ℝ) * (((n-1).choose k : ℝ) * x^((n-1)-k)) := by ring
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    have hpow := add_pow (1 : ℝ) x (n-1)
    have hnm1 : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)
    rw [hnm1] at hpow
    rw [add_comm x 1, hpow]
    apply sum_congr rfl
    intro k _
    rw [one_pow, one_mul]
    ring

theorem sum_range_choose_pow_mul_pred (n : ℕ) (x : ℝ) :
    (∑ k ∈ range (n+1), (n.choose k : ℝ) * x^(n-k) * ((k:ℝ) * ((k:ℝ)-1))) =
      ((n:ℝ) * ((n:ℝ)-1)) * (x+1)^(n-2) := by
  by_cases hn : 2 ≤ n
  · have hterm : ∀ k ∈ range (n-1),
        (n.choose (k+2) : ℝ) * x^(n-(k+2)) * (((k+2:ℕ):ℝ) * (((k+2:ℕ):ℝ)-1)) =
          ((n:ℝ) * ((n:ℝ)-1)) * (((n-2).choose k : ℝ) * x^((n-2)-k)) := by
      intro k hk
      have h1 : n.choose (k+2) * (k+2) = n * (n-1).choose (k+1) := by
        have h := Nat.choose_mul (n := n) (k := k+2) (s := 1) (by omega)
        rwa [Nat.choose_one_right, Nat.choose_one_right] at h
      have h2 : (n-1).choose (k+1) * (k+1) = (n-1) * (n-2).choose k := by
        have h := Nat.choose_mul (n := n-1) (k := k+1) (s := 1) (Nat.succ_pos k)
        rwa [Nat.choose_one_right, Nat.choose_one_right] at h
      have h3 : n.choose (k+2) * ((k+2) * (k+1)) = (n * (n-1)) * (n-2).choose k := by
        calc n.choose (k+2) * ((k+2) * (k+1)) = (n.choose (k+2) * (k+2)) * (k+1) := by ring
          _ = (n * (n-1).choose (k+1)) * (k+1) := by rw [h1]
          _ = n * ((n-1).choose (k+1) * (k+1)) := by ring
          _ = n * ((n-1) * (n-2).choose k) := by rw [h2]
          _ = (n * (n-1)) * (n-2).choose k := by ring
      have h4 : (n.choose (k+2) : ℝ) * (((k+2:ℕ):ℝ) * ((k+1:ℕ):ℝ)) =
          ((n:ℝ) * ((n-1:ℕ):ℝ)) * ((n-2).choose k : ℝ) := by exact_mod_cast h3
      have hexp : n - (k+2) = (n-2) - k := by
        have hkn : k < n - 1 := mem_range.mp hk
        omega
      rw [hexp]
      have h5 : (((k+2:ℕ):ℝ) * (((k+2:ℕ):ℝ) - 1)) = ((k+2:ℕ):ℝ) * ((k+1:ℕ):ℝ) := by
        push_cast
        ring
      have h6 : ((n:ℝ) * ((n:ℝ)-1)) = ((n:ℝ) * ((n-1:ℕ):ℝ)) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      calc (n.choose (k+2) : ℝ) * x^((n-2)-k) * (((k+2:ℕ):ℝ) * (((k+2:ℕ):ℝ)-1))
          = x^((n-2)-k) * ((n.choose (k+2):ℝ) * (((k+2:ℕ):ℝ) * ((k+1:ℕ):ℝ))) := by
            rw [h5]; ring
        _ = x^((n-2)-k) * (((n:ℝ) * ((n-1:ℕ):ℝ)) * ((n-2).choose k : ℝ)) := by rw [h4]
        _ = ((n:ℝ) * ((n:ℝ)-1)) * (((n-2).choose k : ℝ) * x^((n-2)-k)) := by
            rw [← h6]; ring
    have e1 : (∑ k ∈ range (n+1),
          (n.choose k : ℝ) * x^(n-k) * ((k:ℝ) * ((k:ℝ)-1))) =
        ∑ k ∈ range (n-1),
          (n.choose (k+2) : ℝ) * x^(n-(k+2)) * (((k+2:ℕ):ℝ) * (((k+2:ℕ):ℝ)-1)) :=
      sum_range_shift_two (fun k => (n.choose k : ℝ) * x^(n-k) * ((k:ℝ) * ((k:ℝ)-1))) n hn
        (by simp) (by simp)
    rw [e1, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    have hpow := add_pow (1 : ℝ) x (n-2)
    have hnm2 : n - 2 + 1 = n - 1 := by omega
    rw [hnm2] at hpow
    rw [add_comm x 1, hpow]
    apply sum_congr rfl
    intro k _
    rw [one_pow, one_mul]
    ring
  · have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl <;> simp [Finset.sum_range_succ]

theorem softEmptyCount_sq_sum_le {n w : ℕ} (hw : 0 < w) :
    (∑ f : Fin n → Finset (Fin w), ((softBundleEmptyCount f : ℝ))^2) ≤
      (2:ℝ)^(w*n) * (((n:ℝ) * ((2:ℝ)^w)⁻¹) + ((n:ℝ) * ((2:ℝ)^w)⁻¹)^2) := by
  classical
  have h2wpos : (0:ℝ) < (2:ℝ)^w := by positivity
  have hane : ((2:ℝ)^w) ≠ 0 := ne_of_gt h2wpos
  rw [sum_emptyCount_eq_sum_fiber (fun k => ((k:ℝ))^2)]
  have hterm : ∀ k ∈ range (n+1), (((univ.filter (fun f : Fin n → Finset (Fin w) =>
        softBundleEmptyCount f = k)).card : ℝ)) * ((k:ℝ))^2 =
      (n.choose k : ℝ) * ((2:ℝ)^w - 1)^(n-k) * ((k:ℝ) * ((k:ℝ)-1)) +
        (n.choose k : ℝ) * ((2:ℝ)^w - 1)^(n-k) * (k:ℝ) := by
    intro k _
    rw [softBlockFiber_card_real]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    sum_range_choose_pow_mul_pred, sum_range_choose_pow_mul]
  have h1x : ((2:ℝ)^w - 1) + 1 = (2:ℝ)^w := by ring
  rw [h1x, pow_mul]
  have hB : (n:ℝ) * ((2:ℝ)^w)^(n-1) = ((2:ℝ)^w)^n * ((n:ℝ) * ((2:ℝ)^w)⁻¹) := by
    by_cases hn0 : n = 0
    · simp [hn0]
    · have hn1 : (n-1) + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)
      calc (n:ℝ) * ((2:ℝ)^w)^(n-1)
          = (n:ℝ) * (((2:ℝ)^w)^(n-1) * ((2:ℝ)^w) * ((2:ℝ)^w)⁻¹) := by
            rw [mul_assoc, mul_inv_cancel₀ hane, mul_one]
        _ = ((2:ℝ)^w)^n * ((n:ℝ) * ((2:ℝ)^w)⁻¹) := by
            rw [← pow_succ, hn1]; ring
  have hA : ((n:ℝ) * ((n:ℝ)-1)) * ((2:ℝ)^w)^(n-2) ≤
      ((2:ℝ)^w)^n * ((n:ℝ) * ((2:ℝ)^w)⁻¹)^2 := by
    by_cases hn2 : 2 ≤ n
    · have hnn : ((n:ℝ) * ((n:ℝ)-1)) ≤ (n:ℝ)^2 := by
        have hnn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
        nlinarith only [hnn0]
      have heq : ((2:ℝ)^w)^n * ((n:ℝ) * ((2:ℝ)^w)⁻¹)^2 = ((2:ℝ)^w)^(n-2) * (n:ℝ)^2 := by
        have hnm2 : (n-2) + 2 = n := by omega
        have hstep : ((2:ℝ)^w)^n = ((2:ℝ)^w)^(n-2) * ((2:ℝ)^w)^2 := by
          rw [← pow_add, hnm2]
        rw [hstep, mul_pow]
        have hpp : ((2:ℝ)^w)^2 * (((2:ℝ)^w)⁻¹)^2 = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hane, one_pow]
        calc ((2:ℝ)^w)^(n-2) * ((2:ℝ)^w)^2 * ((n:ℝ)^2 * (((2:ℝ)^w)⁻¹)^2)
            = ((2:ℝ)^w)^(n-2) * (n:ℝ)^2 * (((2:ℝ)^w)^2 * (((2:ℝ)^w)⁻¹)^2) := by ring
          _ = ((2:ℝ)^w)^(n-2) * (n:ℝ)^2 := by rw [hpp, mul_one]
      rw [heq]
      have hc : (0:ℝ) ≤ ((2:ℝ)^w)^(n-2) := by positivity
      have hle' := mul_le_mul_of_nonneg_right hnn hc
      calc ((n:ℝ) * ((n:ℝ)-1)) * ((2:ℝ)^w)^(n-2) ≤ (n:ℝ)^2 * ((2:ℝ)^w)^(n-2) := hle'
        _ = ((2:ℝ)^w)^(n-2) * (n:ℝ)^2 := by ring
    · have hz : ((n:ℝ) * ((n:ℝ)-1)) = 0 := by
        have hn01 : n = 0 ∨ n = 1 := by omega
        rcases hn01 with rfl | rfl <;> norm_num
      rw [hz, zero_mul]
      positivity
  have hsplit : ((2:ℝ)^w)^n * (((n:ℝ) * ((2:ℝ)^w)⁻¹) + ((n:ℝ) * ((2:ℝ)^w)⁻¹)^2) =
      ((2:ℝ)^w)^n * ((n:ℝ) * ((2:ℝ)^w)⁻¹) + ((2:ℝ)^w)^n * ((n:ℝ) * ((2:ℝ)^w)⁻¹)^2 := by ring
  rw [hsplit, ← hB]
  linarith only [hA]

theorem softBadCard_ge {n w : ℕ} (hw : 0 < w) (hn : 0 < n) :
    (2:ℝ)^(w*n) * (((n:ℝ) * ((2:ℝ)^w)⁻¹) / (1 + (n:ℝ) * ((2:ℝ)^w)⁻¹)) ≤
      ((badBlockSelections n w).card : ℝ) := by
  classical
  have hcard : ((badBlockSelections n w).card : ℝ) =
      ∑ k ∈ range (n+1), (n.choose k : ℝ) * ((2:ℝ)^w - 1)^(n-k) *
        (if 0 < k then (1:ℝ) else 0) := by
    rw [badBlockSelections_eq]
    have h1 : (((univ.filter (fun f : Fin n → Finset (Fin w) =>
        0 < softBundleEmptyCount f)).card : ℝ)) =
        ∑ f : Fin n → Finset (Fin w), (if 0 < softBundleEmptyCount f then (1:ℝ) else 0) := by
      rw [← Finset.sum_filter]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [h1, sum_emptyCount_eq_sum_fiber (fun k => if 0 < k then (1:ℝ) else 0)]
    apply sum_congr rfl
    intro k _
    rw [softBlockFiber_card_real]
  have htot : (∑ k ∈ range (n+1), (n.choose k : ℝ) * ((2:ℝ)^w - 1)^(n-k) *
        (if 0 < k then (1:ℝ) else 0)) =
      ((2:ℝ)^w)^n - (((2:ℝ)^w - 1))^n := by
    have hsplit : ∀ k ∈ range (n+1), (n.choose k : ℝ) * ((2:ℝ)^w - 1)^(n-k) *
          (if 0 < k then (1:ℝ) else 0) =
        (n.choose k : ℝ) * ((2:ℝ)^w - 1)^(n-k) -
          (if k = 0 then (n.choose k : ℝ) * ((2:ℝ)^w - 1)^(n-k) else 0) := by
      intro k _
      by_cases hk : k = 0
      · subst hk
        simp
      · rw [ite_eq_left (Nat.pos_of_ne_zero hk), ite_eq_right hk]
        ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
    have hsum : (∑ k ∈ range (n+1), (n.choose k : ℝ) * ((2:ℝ)^w - 1)^(n-k)) =
        ((2:ℝ)^w)^n := by
      have hpow := add_pow (1 : ℝ) ((2:ℝ)^w - 1) n
      have h1 : (1:ℝ) + ((2:ℝ)^w - 1) = (2:ℝ)^w := by ring
      rw [h1] at hpow
      rw [hpow]
      apply sum_congr rfl
      intro k _
      rw [one_pow, one_mul]
      ring
    have hsingle : (∑ k ∈ range (n+1),
        (if k = 0 then (n.choose k : ℝ) * ((2:ℝ)^w - 1)^(n-k) else 0)) =
        ((2:ℝ)^w - 1)^n := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb0
        rw [ite_eq_right hb0]
      · simp
    rw [hsum, hsingle]
  rw [hcard, htot, pow_mul]
  have ha : (0:ℝ) < (2:ℝ)^w := by positivity
  have hane : ((2:ℝ)^w) ≠ 0 := ne_of_gt ha
  have hp0 : (0:ℝ) < ((2:ℝ)^w)⁻¹ := by positivity
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have hpos : (0:ℝ) < 1 - ((2:ℝ)^w)⁻¹ := by
    have h2w : (2:ℝ) ≤ (2:ℝ)^w := by
      nth_rewrite 1 [← pow_one (2:ℝ)]
      exact pow_le_pow_right₀ (by norm_num) hw
    have hp_le : ((2:ℝ)^w)⁻¹ ≤ (1:ℝ)/2 := by
      have h := inv_anti₀ (by norm_num : (0:ℝ) < 2) h2w
      simpa using h
    linarith only [hp_le]
  have hge : (1:ℝ) + ((2:ℝ)^w)⁻¹ ≤ (1 - ((2:ℝ)^w)⁻¹)⁻¹ := by
    have hmul : ((1:ℝ) + ((2:ℝ)^w)⁻¹) * (1 - ((2:ℝ)^w)⁻¹) ≤ 1 := by
      nlinarith only [sq_nonneg (((2:ℝ)^w)⁻¹)]
    have h := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hpos.le)
    rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), mul_one, one_mul] at h
    exact h
  have hbern : (1:ℝ) + (n:ℝ) * ((2:ℝ)^w)⁻¹ ≤ ((1 - ((2:ℝ)^w)⁻¹)^n)⁻¹ := by
    have h1 : (1:ℝ) + (n:ℝ) * ((2:ℝ)^w)⁻¹ ≤ (1 + ((2:ℝ)^w)⁻¹)^n :=
      one_add_mul_le_pow (by linarith only [hp0] : (-2:ℝ) ≤ ((2:ℝ)^w)⁻¹) n
    have h2 : (1 + ((2:ℝ)^w)⁻¹)^n ≤ ((1 - ((2:ℝ)^w)⁻¹)^n)⁻¹ := by
      have hpow : ((1 - ((2:ℝ)^w)⁻¹)^n)⁻¹ = (((1 - ((2:ℝ)^w)⁻¹)⁻¹)^n) :=
        (inv_pow _ _).symm
      rw [hpow]
      exact pow_le_pow_left₀ (by positivity) hge n
    exact le_trans h1 h2
  have hprod : (1 - ((2:ℝ)^w)⁻¹)^n * (1 + (n:ℝ) * ((2:ℝ)^w)⁻¹) ≤ 1 := by
    have hpos1 : (0:ℝ) < (1 - ((2:ℝ)^w)⁻¹)^n := pow_pos hpos n
    have h3 := mul_le_mul_of_nonneg_right hbern hpos1.le
    rw [inv_mul_cancel₀ (ne_of_gt hpos1)] at h3
    linarith only [h3]
  have hple : ((2:ℝ)^w - 1) = ((2:ℝ)^w) * (1 - ((2:ℝ)^w)⁻¹) := by
    rw [mul_sub, mul_one, mul_inv_cancel₀ hane]
  rw [hple, mul_pow]
  have hle : ((2:ℝ)^w)^n * (1 - ((2:ℝ)^w)⁻¹)^n ≤
      ((2:ℝ)^w)^n * (1 / (1 + (n:ℝ) * ((2:ℝ)^w)⁻¹)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 1 + (n:ℝ) * ((2:ℝ)^w)⁻¹)]
    exact hprod
  have hge2 : ((2:ℝ)^w)^n - ((2:ℝ)^w)^n * (1 / (1 + (n:ℝ) * ((2:ℝ)^w)⁻¹)) =
      ((2:ℝ)^w)^n * (((n:ℝ) * ((2:ℝ)^w)⁻¹) / (1 + (n:ℝ) * ((2:ℝ)^w)⁻¹)) := by
    have hne : (1:ℝ) + (n:ℝ) * ((2:ℝ)^w)⁻¹ ≠ 0 := by positivity
    field_simp
    ring
  rw [← hge2]
  linarith only [hle]

theorem softBadFiber_center_sq_le {n w : ℕ} (hw : 0 < w)
    (hnum : n ≤ 710 * 2^w) :
    (∑ k ∈ range (n+1), (if 0 < k then
        (((univ.filter (fun f : Fin n → Finset (Fin w) =>
          softBundleEmptyCount f = k)).card : ℝ)) *
          ((((n:ℝ) - k) * softNonemptyMean w -
            countMean (badBlockSelections n w) bundleBlockSize)^2)
      else 0)) ≤
    ((badBlockSelections n w).card : ℝ) * (711^2 * (w:ℝ)^2) := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    have hbad : badBlockSelections 0 w = ∅ := by
      rw [badBlockSelections_eq]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      have hκle : softBundleEmptyCount f ≤ 0 := by
        unfold softBundleEmptyCount
        calc (emptyBundleIndices f).card ≤ (univ : Finset (Fin 0)).card := card_le_univ _
          _ = 0 := by simp
      have hpos : 0 < softBundleEmptyCount f := (mem_filter.mp hf).2
      omega
    rw [hbad]
    simp
  · have hn1 : 0 < n := Nat.pos_of_ne_zero hn0
    have hle : ∀ f : Fin n → Finset (Fin w), softBundleEmptyCount f ≤ n := by
      intro f
      unfold softBundleEmptyCount
      calc (emptyBundleIndices f).card ≤ (univ : Finset (Fin n)).card := card_le_univ _
        _ = n := by simp
    have hmem : (fun _ : Fin n => (∅ : Finset (Fin w))) ∈ badBlockSelections n w := by
      rw [badBlockSelections_eq, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have heq : softBundleEmptyCount (fun _ : Fin n => (∅ : Finset (Fin w))) = n := by
        unfold softBundleEmptyCount emptyBundleIndices
        simp
      rw [heq]
      exact hn1
    have hcardpos : 0 < (badBlockSelections n w).card := card_pos.mpr ⟨_, hmem⟩
    set μb : ℝ := countMean (badBlockSelections n w) bundleBlockSize with hμb
    set cardBad : ℝ := ((badBlockSelections n w).card : ℝ) with hcardBad
    set a : ℝ := countMean (badBlockSelections n w)
      (fun f => (softBundleEmptyCount f : ℝ)) with ha
    have hcardBad_pos : (0:ℝ) < cardBad := by
      rw [hcardBad]
      exact_mod_cast hcardpos
    have hcardne : cardBad ≠ 0 := ne_of_gt hcardBad_pos
    have hcardne' : ((badBlockSelections n w).card : ℝ) ≠ 0 := by
      rw [← hcardBad]
      exact hcardne
    have hgroup_bad : ∀ F : ℕ → ℝ,
        (∑ f ∈ badBlockSelections n w, F (softBundleEmptyCount f)) =
          ∑ k ∈ range (n+1), (((univ.filter (fun f : Fin n → Finset (Fin w) =>
            softBundleEmptyCount f = k)).card : ℝ)) * (if 0 < k then F k else 0) := by
      intro F
      rw [badBlockSelections_eq, Finset.sum_filter,
        sum_emptyCount_eq_sum_fiber (fun k => if 0 < k then F k else 0)]
    have hfiber_mean : ∀ k, (∑ f ∈ univ.filter (fun f : Fin n → Finset (Fin w) =>
        softBundleEmptyCount f = k), bundleBlockSize f) =
        (((univ.filter (fun f : Fin n → Finset (Fin w) =>
          softBundleEmptyCount f = k)).card : ℝ)) * (((n:ℝ) - k) * softNonemptyMean w) := by
      intro k
      by_cases hk : k ≤ n
      · have hcard0 : ((univ.filter (fun f : Fin n → Finset (Fin w) =>
            softBundleEmptyCount f = k)).card : ℝ) ≠ 0 := by
          obtain ⟨f0, hf0⟩ := softBundleEmptyCount_choice hk hw
          have hpos : 0 < (univ.filter (fun f : Fin n → Finset (Fin w) =>
              softBundleEmptyCount f = k)).card :=
            card_pos.mpr ⟨f0, mem_filter.mpr ⟨mem_univ _, hf0⟩⟩
          exact_mod_cast hpos.ne'
        have hmean := softBlockFiber_mean (hb := False) (n := n) (w := w) k hw hk
        have hfun : (fun f : Fin n → Finset (Fin w) =>
            ∑ j, if False ∧ f j = ∅ then softNonemptyMean w else ((f j).card : ℝ)) =
            bundleBlockSize := by
          funext f
          simp [bundleBlockSize]
        rw [hfun] at hmean
        rw [ite_eq_right not_false] at hmean
        have hfilter : (univ.filter (fun f : Fin n → Finset (Fin w) =>
            (univ.filter (fun i => f i = ∅)).card = k)) =
            univ.filter (fun f : Fin n → Finset (Fin w) => softBundleEmptyCount f = k) := rfl
        rw [hfilter] at hmean
        unfold countMean at hmean
        rw [← hmean]
        exact (mul_div_cancel₀ _ hcard0).symm
      · have hempty : univ.filter (fun f : Fin n → Finset (Fin w) =>
            softBundleEmptyCount f = k) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro f hf
          have hf2 := (mem_filter.mp hf).2
          have hlef := hle f
          omega
        rw [hempty]
        simp
    have hgroup_bad_bundle : (∑ f ∈ badBlockSelections n w, bundleBlockSize f) =
        ∑ k ∈ range (n+1), (((univ.filter (fun f : Fin n → Finset (Fin w) =>
          softBundleEmptyCount f = k)).card : ℝ)) *
            (if 0 < k then (((n:ℝ) - k) * softNonemptyMean w) else 0) := by
      rw [badBlockSelections_eq, Finset.sum_filter]
      rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin n → Finset (Fin w))))
        (t := range (n+1)) (g := fun f => softBundleEmptyCount f)
        (fun f _ => mem_range.mpr (Nat.lt_succ_of_le (hle f)))]
      apply sum_congr rfl
      intro k _
      by_cases hk : 0 < k
      · rw [ite_eq_left hk]
        have hterm : ∀ f ∈ univ.filter (fun f : Fin n → Finset (Fin w) =>
            softBundleEmptyCount f = k),
            (if 0 < softBundleEmptyCount f then bundleBlockSize f else 0) =
              bundleBlockSize f := by
          intro f hf
          rw [ite_eq_left (by rw [(mem_filter.mp hf).2]; exact hk)]
        rw [Finset.sum_congr rfl hterm, hfiber_mean k]
      · rw [ite_eq_right hk, mul_zero]
        apply sum_eq_zero
        intro f hf
        rw [(mem_filter.mp hf).2, ite_eq_right hk]
    have hκsum : (∑ f ∈ badBlockSelections n w, (softBundleEmptyCount f : ℝ)) =
        cardBad * a := by
      rw [ha, hcardBad]
      unfold countMean
      exact (mul_div_cancel₀ _ hcardne').symm
    have hsum_bbs : (∑ f ∈ badBlockSelections n w, bundleBlockSize f) = cardBad * μb := by
      rw [hμb, hcardBad]
      unfold countMean
      exact (mul_div_cancel₀ _ hcardne').symm
    have hσ : (∑ k ∈ range (n+1), (((univ.filter (fun f : Fin n → Finset (Fin w) =>
          softBundleEmptyCount f = k)).card : ℝ)) *
            (if 0 < k then ((n:ℝ) - k) else 0)) =
        cardBad * ((n:ℝ) - a) := by
      have h1 := hgroup_bad (fun k => ((n:ℝ) - k))
      rw [← h1, Finset.sum_sub_distrib, hκsum]
      simp only [Finset.sum_const, nsmul_eq_mul, ← hcardBad]
      ring
    have hbadmean : μb = softNonemptyMean w * ((n:ℝ) - a) := by
      have h1 : (∑ f ∈ badBlockSelections n w, bundleBlockSize f) =
          softNonemptyMean w * (cardBad * ((n:ℝ) - a)) := by
        rw [hgroup_bad_bundle]
        have hterm : ∀ k ∈ range (n+1), (((univ.filter (fun f : Fin n → Finset (Fin w) =>
              softBundleEmptyCount f = k)).card : ℝ)) *
              (if 0 < k then (((n:ℝ) - k) * softNonemptyMean w) else 0) =
            softNonemptyMean w * ((((univ.filter (fun f : Fin n → Finset (Fin w) =>
              softBundleEmptyCount f = k)).card : ℝ)) *
              (if 0 < k then ((n:ℝ) - k) else 0)) := by
          intro k _
          by_cases hk : 0 < k
          · rw [ite_eq_left hk, ite_eq_left hk]; ring
          · rw [ite_eq_right hk, ite_eq_right hk]; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hσ]
      have h2 : cardBad * μb = cardBad * (softNonemptyMean w * ((n:ℝ) - a)) := by
        rw [← hsum_bbs, h1]
        ring
      exact mul_left_cancel₀ hcardne h2
    have hS1 : (∑ k ∈ range (n+1), (((univ.filter (fun f : Fin n → Finset (Fin w) =>
          softBundleEmptyCount f = k)).card : ℝ)) *
            (if 0 < k then (1:ℝ) else 0)) = cardBad := by
      rw [← hgroup_bad (fun _ => (1:ℝ))]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcardBad]
    have hS2 : (∑ k ∈ range (n+1), (((univ.filter (fun f : Fin n → Finset (Fin w) =>
          softBundleEmptyCount f = k)).card : ℝ)) *
            (if 0 < k then (k:ℝ) else 0)) = cardBad * a := by
      rw [← hgroup_bad (fun k => (k:ℝ))]
      exact hκsum
    have hS3 : (∑ k ∈ range (n+1), (if 0 < k then
          (((univ.filter (fun f : Fin n → Finset (Fin w) =>
            softBundleEmptyCount f = k)).card : ℝ)) * ((k:ℝ) - a)^2 else 0)) ≤
        (∑ k ∈ range (n+1), (((univ.filter (fun f : Fin n → Finset (Fin w) =>
            softBundleEmptyCount f = k)).card : ℝ)) * (k:ℝ)^2) := by
      have hexpand : (∑ k ∈ range (n+1), (if 0 < k then
            (((univ.filter (fun f : Fin n → Finset (Fin w) =>
              softBundleEmptyCount f = k)).card : ℝ)) * ((k:ℝ) - a)^2 else 0)) =
          (∑ k ∈ range (n+1), (if 0 < k then
            (((univ.filter (fun f : Fin n → Finset (Fin w) =>
              softBundleEmptyCount f = k)).card : ℝ)) * (k:ℝ)^2 else 0)) -
            cardBad * a^2 := by
        have hterm : ∀ k ∈ range (n+1), (if 0 < k then
              (((univ.filter (fun f : Fin n → Finset (Fin w) =>
                softBundleEmptyCount f = k)).card : ℝ)) * ((k:ℝ) - a)^2 else 0) =
            (if 0 < k then (((univ.filter (fun f : Fin n → Finset (Fin w) =>
                softBundleEmptyCount f = k)).card : ℝ)) * (k:ℝ)^2 else 0) -
              2*a*((((univ.filter (fun f : Fin n → Finset (Fin w) =>
                softBundleEmptyCount f = k)).card : ℝ)) *
                (if 0 < k then (k:ℝ) else 0)) +
              a^2*((((univ.filter (fun f : Fin n → Finset (Fin w) =>
                softBundleEmptyCount f = k)).card : ℝ)) *
                (if 0 < k then (1:ℝ) else 0)) := by
          intro k _
          by_cases hk : 0 < k
          · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk, ite_eq_left hk]; ring
          · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right hk, ite_eq_right hk]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, hS2, hS1]
        ring
      rw [hexpand]
      have hle : (∑ k ∈ range (n+1), (if 0 < k then
            (((univ.filter (fun f : Fin n → Finset (Fin w) =>
              softBundleEmptyCount f = k)).card : ℝ)) * (k:ℝ)^2 else 0)) ≤
          (∑ k ∈ range (n+1), (((univ.filter (fun f : Fin n → Finset (Fin w) =>
              softBundleEmptyCount f = k)).card : ℝ)) * (k:ℝ)^2) := by
        apply Finset.sum_le_sum
        intro k _
        by_cases hk : 0 < k
        · rw [ite_eq_left hk]
        · rw [ite_eq_right hk]
          positivity
      have hnn : (0:ℝ) ≤ cardBad * a^2 :=
        mul_nonneg hcardBad_pos.le (by positivity)
      linarith only [hle, hnn]
    have hS4 : (∑ k ∈ range (n+1), (((univ.filter (fun f : Fin n → Finset (Fin w) =>
          softBundleEmptyCount f = k)).card : ℝ)) * (k:ℝ)^2) ≤
        (2:ℝ)^(w*n) * (((n:ℝ) * ((2:ℝ)^w)⁻¹) + ((n:ℝ) * ((2:ℝ)^w)⁻¹)^2) := by
      rw [← sum_emptyCount_eq_sum_fiber (fun k => ((k:ℝ))^2)]
      exact softEmptyCount_sq_sum_le hw
    have hLHS : (∑ k ∈ range (n+1), (if 0 < k then
          (((univ.filter (fun f : Fin n → Finset (Fin w) =>
            softBundleEmptyCount f = k)).card : ℝ)) *
            ((((n:ℝ) - k) * softNonemptyMean w - μb)^2) else 0)) =
        (softNonemptyMean w)^2 * (∑ k ∈ range (n+1), (if 0 < k then
          (((univ.filter (fun f : Fin n → Finset (Fin w) =>
            softBundleEmptyCount f = k)).card : ℝ)) * ((k:ℝ) - a)^2 else 0)) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro k _
      by_cases hk : 0 < k
      · rw [ite_eq_left hk, ite_eq_left hk, hbadmean]
        ring
      · rw [ite_eq_right hk, ite_eq_right hk]
        simp
    have hμsq : (softNonemptyMean w)^2 ≤ (w:ℝ)^2 :=
      pow_le_pow_left₀ (softNonemptyMean_nonneg w) (softNonemptyMean_le w) 2
    have hnp711 : (1:ℝ) + (n:ℝ) * ((2:ℝ)^w)⁻¹ ≤ 711 := by
      have ha2 : (0:ℝ) < (2:ℝ)^w := by positivity
      have hnR : (n:ℝ) ≤ 710 * (2:ℝ)^w := by exact_mod_cast hnum
      have hle710 : (n:ℝ) * ((2:ℝ)^w)⁻¹ ≤ 710 := by
        calc (n:ℝ) * ((2:ℝ)^w)⁻¹ ≤ (710 * (2:ℝ)^w) * ((2:ℝ)^w)⁻¹ :=
              mul_le_mul_of_nonneg_right hnR (by positivity)
          _ = 710 := by rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt ha2), mul_one]
      linarith only [hle710]
    have hsq711 : (1 + (n:ℝ) * ((2:ℝ)^w)⁻¹)^2 ≤ 711^2 :=
      pow_le_pow_left₀ (by positivity) hnp711 2
    have hstep : (2:ℝ)^(w*n) * (((n:ℝ) * ((2:ℝ)^w)⁻¹) + ((n:ℝ) * ((2:ℝ)^w)⁻¹)^2) ≤
        cardBad * (1 + (n:ℝ) * ((2:ℝ)^w)⁻¹)^2 := by
      have hnppos : (0:ℝ) < 1 + (n:ℝ) * ((2:ℝ)^w)⁻¹ := by positivity
      have h1 : (2:ℝ)^(w*n) * (((n:ℝ) * ((2:ℝ)^w)⁻¹) /
          (1 + (n:ℝ) * ((2:ℝ)^w)⁻¹)) ≤ cardBad := by
        rw [hcardBad]
        exact softBadCard_ge hw hn1
      have h2 : (2:ℝ)^(w*n) * ((n:ℝ) * ((2:ℝ)^w)⁻¹) ≤
          cardBad * (1 + (n:ℝ) * ((2:ℝ)^w)⁻¹) := by
        have h3 := mul_le_mul_of_nonneg_right h1 hnppos.le
        rwa [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hnppos)] at h3
      have h4 := mul_le_mul_of_nonneg_right h2 hnppos.le
      have heq1 : (2:ℝ)^(w*n) * (((n:ℝ) * ((2:ℝ)^w)⁻¹) + ((n:ℝ) * ((2:ℝ)^w)⁻¹)^2) =
          (2:ℝ)^(w*n) * ((n:ℝ) * ((2:ℝ)^w)⁻¹) * (1 + (n:ℝ) * ((2:ℝ)^w)⁻¹) := by ring
      have heq2 : cardBad * (1 + (n:ℝ) * ((2:ℝ)^w)⁻¹)^2 =
          (cardBad * (1 + (n:ℝ) * ((2:ℝ)^w)⁻¹)) * (1 + (n:ℝ) * ((2:ℝ)^w)⁻¹) := by ring
      rw [heq1, heq2]
      exact h4
    calc (∑ k ∈ range (n+1), (if 0 < k then
            (((univ.filter (fun f : Fin n → Finset (Fin w) =>
              softBundleEmptyCount f = k)).card : ℝ)) *
              ((((n:ℝ) - k) * softNonemptyMean w - μb)^2) else 0))
        = (softNonemptyMean w)^2 * (∑ k ∈ range (n+1), (if 0 < k then
            (((univ.filter (fun f : Fin n → Finset (Fin w) =>
              softBundleEmptyCount f = k)).card : ℝ)) * ((k:ℝ) - a)^2 else 0)) := hLHS
      _ ≤ (softNonemptyMean w)^2 * (∑ k ∈ range (n+1),
            (((univ.filter (fun f : Fin n → Finset (Fin w) =>
              softBundleEmptyCount f = k)).card : ℝ)) * (k:ℝ)^2) :=
          mul_le_mul_of_nonneg_left hS3 (by positivity)
      _ ≤ (softNonemptyMean w)^2 * ((2:ℝ)^(w*n) *
            (((n:ℝ) * ((2:ℝ)^w)⁻¹) + ((n:ℝ) * ((2:ℝ)^w)⁻¹)^2)) :=
          mul_le_mul_of_nonneg_left hS4 (by positivity)
      _ ≤ (softNonemptyMean w)^2 * (cardBad * (1 + (n:ℝ) * ((2:ℝ)^w)⁻¹)^2) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ ≤ (w:ℝ)^2 * (cardBad * 711^2) :=
          mul_le_mul hμsq (mul_le_mul_of_nonneg_left hsq711 hcardBad_pos.le)
            (mul_nonneg hcardBad_pos.le (by positivity)) (by positivity)
      _ = cardBad * (711^2 * (w:ℝ)^2) := by ring

theorem softMF_fiber_sum (hw : ∀ v, 0 < expanderWidths m a b v)
    (B : Finset (Fin m ⊕ Fin m))
    (u : ∀ v, Fin (expanderBundleNumbers q r v + 1)) :
    (∑ ch ∈ univ.filter (fun ch : BlockBundlePick (expanderBundleNumbers q r)
        (expanderWidths m a b) => ∀ v, softEmptyCounts ch v = (u v).val),
      softMF (q:=q) (r:=r) B ch) =
    (((univ.filter (fun ch : BlockBundlePick (expanderBundleNumbers q r)
        (expanderWidths m a b) => ∀ v, softEmptyCounts ch v = (u v).val)).card : ℝ)) *
      softCodeCenter (a:=a) (b:=b) (q:=q) (r:=r) B u := by
  classical
  set Fκ := univ.filter (fun ch : BlockBundlePick (expanderBundleNumbers q r)
    (expanderWidths m a b) => ∀ v, softEmptyCounts ch v = (u v).val) with hFκ
  have hNv : ∀ v, Nonempty {chv : ∀ j : Fin (expanderBundleNumbers q r v),
      Finset (Fin (expanderWidths m a b v)) // softBundleEmptyCount chv = (u v).val} := by
    intro v
    obtain ⟨f0, hf0⟩ := softBundleEmptyCount_choice (n := expanderBundleNumbers q r v)
      (w := expanderWidths m a b v) (κv := (u v).val)
      (by have h := (u v).isLt; omega) (hw v)
    exact ⟨⟨f0, hf0⟩⟩
  set emb : (∀ v, {chv : ∀ j : Fin (expanderBundleNumbers q r v),
      Finset (Fin (expanderWidths m a b v)) // softBundleEmptyCount chv = (u v).val}) ↪
      BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b) :=
    ⟨fun s v => (s v).1, fun s t h => funext (fun v => Subtype.ext (congrFun h v))⟩ with hemb
  have hmap : univ.map emb = Fκ := by
    ext ch
    simp only [mem_map, mem_univ, true_and, hFκ, mem_filter]
    constructor
    · rintro ⟨s, rfl⟩
      exact fun v => (s v).2
    · intro hch
      exact ⟨fun v => ⟨ch v, hch v⟩, rfl⟩
  have hμ : ∀ v, countMean univ
      (fun sv : {chv : ∀ j : Fin (expanderBundleNumbers q r v),
        Finset (Fin (expanderWidths m a b v)) // softBundleEmptyCount chv = (u v).val} =>
        softFilledMean (q:=q) (r:=r) B v sv.1) =
      softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) B v (u v).val := by
    intro v
    have hκ : (u v).val ≤ expanderBundleNumbers q r v := by
      have h := (u v).isLt
      omega
    have h1 := softBlockFiber_mean (v ∈ B) (u v).val (hw v) hκ
    have h2 := countMean_subtype_filter
      (p := fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
        Finset (Fin (expanderWidths m a b v)) => softBundleEmptyCount chv = (u v).val)
      (f := softFilledMean (q:=q) (r:=r) B v)
    rw [h2]
    unfold softBlockCenter
    exact h1
  have : ∀ v, Nonempty {chv : ∀ j : Fin (expanderBundleNumbers q r v),
      Finset (Fin (expanderWidths m a b v)) // softBundleEmptyCount chv = (u v).val} := hNv
  have hprod := countMean_uniform_product
    (C := fun v => {chv : ∀ j : Fin (expanderBundleNumbers q r v),
      Finset (Fin (expanderWidths m a b v)) // softBundleEmptyCount chv = (u v).val})
    (f := fun v (sv : {chv : ∀ j : Fin (expanderBundleNumbers q r v),
      Finset (Fin (expanderWidths m a b v)) // softBundleEmptyCount chv = (u v).val}) =>
      softFilledMean (q:=q) (r:=r) B v sv.1)
  simp_rw [hμ] at hprod
  have hsum_eq : (∑ ch ∈ Fκ, softMF (q:=q) (r:=r) B ch) =
      ∑ s : ∀ v, {chv : ∀ j : Fin (expanderBundleNumbers q r v),
        Finset (Fin (expanderWidths m a b v)) // softBundleEmptyCount chv = (u v).val},
        ∑ v, softFilledMean (q:=q) (r:=r) B v (s v).1 := by
    rw [← hmap, Finset.sum_map]
    apply sum_congr rfl
    intro s _
    rfl
  rw [hsum_eq]
  unfold softCodeCenter
  rw [← hprod]
  unfold countMean
  rw [Finset.card_univ]
  have hcard : Fintype.card (∀ v, {chv : ∀ j : Fin (expanderBundleNumbers q r v),
      Finset (Fin (expanderWidths m a b v)) // softBundleEmptyCount chv = (u v).val}) =
      Fκ.card := by
    rw [← Finset.card_univ, ← Finset.card_map emb, hmap]
  rw [hcard]
  have hne : ((Fκ.card : ℝ)) ≠ 0 := by
    have hpos : 0 < Fκ.card := by
      rw [← hmap, Finset.card_map, Finset.card_univ]
      exact Fintype.card_pos
    exact_mod_cast hpos.ne'
  rw [mul_div_cancel₀ _ hne]

theorem softFiber_card_eq_prod (u : ∀ v, Fin (expanderBundleNumbers q r v + 1)) :
    (((univ.filter (fun ch : BlockBundlePick (expanderBundleNumbers q r)
        (expanderWidths m a b) => ∀ v, softEmptyCounts ch v = (u v).val)).card : ℝ)) =
      ∏ v, (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
        Finset (Fin (expanderWidths m a b v)) =>
          softBundleEmptyCount chv = (u v).val)).card : ℝ)) := by
  classical
  have h1 : (univ.filter (fun ch : BlockBundlePick (expanderBundleNumbers q r)
        (expanderWidths m a b) => ∀ v, softEmptyCounts ch v = (u v).val)) =
      univ.filter (fun ch => blockEmptyCounts (expanderBundleNumbers q r)
        (expanderWidths m a b) ch = fun v => (u v).val) := by
    apply Finset.filter_congr
    intro ch _
    constructor
    · intro h
      funext v
      exact h v
    · intro h v
      exact congrFun h v
  rw [h1, blockEmptyCounts_card, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro v _
  have hcast : (((2^(expanderWidths m a b v) - 1 : ℕ)) : ℝ) =
      (2:ℝ)^(expanderWidths m a b v) - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [softBlockFiber_card_real, Nat.cast_mul, Nat.cast_pow, hcast]

theorem softWp_sum_kappa (X : Finset (Fin m ⊕ Fin m))
    (F : (∀ v, Fin (expanderBundleNumbers q r v + 1)) → ℝ) :
    (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
      softWp (E:=E) X ch * F (fun v => ⟨softEmptyCounts ch v,
        Nat.lt_succ_of_le (softEmptyCounts_le ch v)⟩)) =
      ∑ u : ∀ v, Fin (expanderBundleNumbers q r v + 1),
        (if ∀ v, 0 < (u v).val ↔ v ∈ X then
          (1/2:ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) *
            (∏ v, (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
              Finset (Fin (expanderWidths m a b v)) =>
                softBundleEmptyCount chv = (u v).val)).card : ℝ))) * F u
         else 0) := by
  classical
  rw [softWp_fiber_sum X (Φ := fun ch => F (fun v => ⟨softEmptyCounts ch v,
    Nat.lt_succ_of_le (softEmptyCounts_le ch v)⟩))]
  apply sum_congr rfl
  intro u _
  by_cases hpat : ∀ v, 0 < (u v).val ↔ v ∈ X
  · rw [ite_eq_left hpat, ite_eq_left hpat]
    have hconst : ∀ ch ∈ univ.filter (fun ch : BlockBundlePick (expanderBundleNumbers q r)
        (expanderWidths m a b) => ∀ v, softEmptyCounts ch v = (u v).val),
        F (fun v => ⟨softEmptyCounts ch v, Nat.lt_succ_of_le (softEmptyCounts_le ch v)⟩) =
          F u := by
      intro ch hch
      have hcounts : ∀ v, softEmptyCounts ch v = (u v).val := (mem_filter.mp hch).2
      congr 1
      funext v
      exact Fin.ext (hcounts v)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      ← softFiber_card_eq_prod u]
    ring
  · rw [ite_eq_right hpat, ite_eq_right hpat]

/-- Weight of the remaining empty-count coordinates after fixing an isolated
block coordinate to zero. -/
noncomputable def softRestWeight (v0 : Fin m ⊕ Fin m)
    (rest : ∀ w : {w // w ≠ v0}, Fin (expanderBundleNumbers q r w.1 + 1)) : ℝ :=
  (1/2:ℝ)^(48 * ∑ e ∈ softBlockEdges E,
    ((((Equiv.piSplitAt v0 (fun v => Fin (expanderBundleNumbers q r v + 1))).symm
      ((⟨0, Nat.succ_pos _⟩ : Fin (expanderBundleNumbers q r v0 + 1)), rest)) e.1).val : ℝ) *
    ((((Equiv.piSplitAt v0 (fun v => Fin (expanderBundleNumbers q r v + 1))).symm
      ((⟨0, Nat.succ_pos _⟩ : Fin (expanderBundleNumbers q r v0 + 1)), rest)) e.2).val : ℝ)) *
  ∏ w : {w // w ≠ v0}, (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r w.1),
    Finset (Fin (expanderWidths m a b w.1)) =>
      softBundleEmptyCount chv = (rest w).val)).card : ℝ))

theorem softκ_factor_isolated {X : Finset (Fin m ⊕ Fin m)} {v0 : Fin m ⊕ Fin m}
    (hv0 : v0 ∈ isolatedBadBlocks (softBlockEdges E) X)
    (f : ℕ → ℝ)
    (g : (∀ w : {w // w ≠ v0}, Fin (expanderBundleNumbers q r w.1 + 1)) → ℝ) :
    (∑ u : ∀ v, Fin (expanderBundleNumbers q r v + 1),
      (if ∀ v, 0 < (u v).val ↔ v ∈ X then
        (1/2:ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) *
          (∏ v, (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
            Finset (Fin (expanderWidths m a b v)) =>
              softBundleEmptyCount chv = (u v).val)).card : ℝ))) * f (u v0).val *
          g (fun w => u w.1)
       else 0)) =
    (∑ rest : ∀ w : {w // w ≠ v0}, Fin (expanderBundleNumbers q r w.1 + 1),
      (if ∀ w : {w // w ≠ v0}, 0 < (rest w).val ↔ w.1 ∈ X then
        softRestWeight (a:=a) (b:=b) (E:=E) v0 rest * g rest else 0)) *
    (∑ k : Fin (expanderBundleNumbers q r v0 + 1),
      (if 0 < k.val ↔ v0 ∈ X then
        (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v0),
          Finset (Fin (expanderWidths m a b v0)) =>
            softBundleEmptyCount chv = k.val)).card : ℝ)) * f k.val else 0)) := by
  classical
  set e := Equiv.piSplitAt v0 (fun v => Fin (expanderBundleNumbers q r v + 1)) with he
  have happly0 : ∀ (k : Fin (expanderBundleNumbers q r v0 + 1))
      (rest : ∀ w : {w // w ≠ v0}, Fin (expanderBundleNumbers q r w.1 + 1)),
      (e.symm (k, rest)) v0 = k := by
    intro k rest
    simp [e, Equiv.piSplitAt]
  have happly : ∀ (k : Fin (expanderBundleNumbers q r v0 + 1))
      (rest : ∀ w : {w // w ≠ v0}, Fin (expanderBundleNumbers q r w.1 + 1))
      (w : {w // w ≠ v0}), (e.symm (k, rest)) w.1 = rest w := by
    intro k rest w
    simp [e, Equiv.piSplitAt, w.2]
  have hpat : ∀ (k : Fin (expanderBundleNumbers q r v0 + 1))
      (rest : ∀ w : {w // w ≠ v0}, Fin (expanderBundleNumbers q r w.1 + 1)),
      (∀ v, 0 < ((e.symm (k, rest)) v).val ↔ v ∈ X) ↔
        (0 < k.val ↔ v0 ∈ X) ∧ (∀ w : {w // w ≠ v0}, 0 < (rest w).val ↔ w.1 ∈ X) := by
    intro k rest
    constructor
    · intro h
      constructor
      · have h0 := h v0
        rwa [happly0 k rest] at h0
      · intro w
        have hw := h w.1
        rwa [happly k rest w] at hw
    · rintro ⟨h0, hrest⟩ v
      by_cases hv : v = v0
      · subst hv
        rwa [happly0 k rest]
      · have hw := hrest ⟨v, hv⟩
        rwa [happly k rest ⟨v, hv⟩]
  have hexp : ∀ (k : Fin (expanderBundleNumbers q r v0 + 1))
      (rest : ∀ w : {w // w ≠ v0}, Fin (expanderBundleNumbers q r w.1 + 1)),
      (∀ w : {w // w ≠ v0}, 0 < (rest w).val ↔ w.1 ∈ X) →
      (∑ e' ∈ softBlockEdges E, (((e.symm (k, rest)) e'.1).val : ℝ) *
          (((e.symm (k, rest)) e'.2).val : ℝ)) =
        (∑ e' ∈ softBlockEdges E,
          (((e.symm ((⟨0, Nat.succ_pos _⟩ :
            Fin (expanderBundleNumbers q r v0 + 1)), rest)) e'.1).val : ℝ) *
          (((e.symm ((⟨0, Nat.succ_pos _⟩ :
            Fin (expanderBundleNumbers q r v0 + 1)), rest)) e'.2).val : ℝ)) := by
    intro k rest hrest
    apply Finset.sum_congr rfl
    intro e' he'
    by_cases h1 : e'.1 = v0
    · by_cases h2 : e'.2 = v0
      · exfalso
        have hv0X : v0 ∈ X := (mem_sdiff.mp hv0).1
        have hnot := (isolated_other_notMem hv0 he' (Or.inl h1)).1 h1
        rw [h2] at hnot
        exact hnot hv0X
      · have hother : e'.2 ∉ X := (isolated_other_notMem hv0 he' (Or.inl h1)).1 h1
        have happ2 : (e.symm (k, rest)) e'.2 = rest ⟨e'.2, h2⟩ :=
          happly k rest ⟨e'.2, h2⟩
        have hval2 : ((e.symm (k, rest)) e'.2).val = 0 := by
          rw [happ2]
          have hpat2 := hrest ⟨e'.2, h2⟩
          exact Nat.eq_zero_of_not_pos (fun hpos => hother (hpat2.mp hpos))
        have hval0 : ((e.symm ((⟨0, Nat.succ_pos _⟩ :
            Fin (expanderBundleNumbers q r v0 + 1)), rest)) e'.1).val = 0 := by
          rw [h1, happly0]
        rw [hval2, hval0]
        simp
    · by_cases h2 : e'.2 = v0
      · have hother : e'.1 ∉ X := (isolated_other_notMem hv0 he' (Or.inr h2)).2 h2
        have happ1 : (e.symm (k, rest)) e'.1 = rest ⟨e'.1, h1⟩ :=
          happly k rest ⟨e'.1, h1⟩
        have hval1 : ((e.symm (k, rest)) e'.1).val = 0 := by
          rw [happ1]
          have hpat1 := hrest ⟨e'.1, h1⟩
          exact Nat.eq_zero_of_not_pos (fun hpos => hother (hpat1.mp hpos))
        have hval0 : ((e.symm ((⟨0, Nat.succ_pos _⟩ :
            Fin (expanderBundleNumbers q r v0 + 1)), rest)) e'.2).val = 0 := by
          rw [h2, happly0]
        rw [hval1, hval0]
        simp
      · have happ1 : (e.symm (k, rest)) e'.1 = rest ⟨e'.1, h1⟩ :=
          happly k rest ⟨e'.1, h1⟩
        have happ2 : (e.symm (k, rest)) e'.2 = rest ⟨e'.2, h2⟩ :=
          happly k rest ⟨e'.2, h2⟩
        have happ1' : (e.symm ((⟨0, Nat.succ_pos _⟩ :
            Fin (expanderBundleNumbers q r v0 + 1)), rest)) e'.1 = rest ⟨e'.1, h1⟩ :=
          happly _ rest ⟨e'.1, h1⟩
        have happ2' : (e.symm ((⟨0, Nat.succ_pos _⟩ :
            Fin (expanderBundleNumbers q r v0 + 1)), rest)) e'.2 = rest ⟨e'.2, h2⟩ :=
          happly _ rest ⟨e'.2, h2⟩
        rw [happ1, happ2, happ1', happ2']
  have hprod_split : ∀ (k : Fin (expanderBundleNumbers q r v0 + 1))
      (rest : ∀ w : {w // w ≠ v0}, Fin (expanderBundleNumbers q r w.1 + 1)),
      (∏ v, (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
          Finset (Fin (expanderWidths m a b v)) =>
            softBundleEmptyCount chv = ((e.symm (k, rest)) v).val)).card : ℝ))) =
        (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v0),
          Finset (Fin (expanderWidths m a b v0)) =>
            softBundleEmptyCount chv = k.val)).card : ℝ)) *
          ∏ w : {w // w ≠ v0}, (((univ.filter
            (fun chv : ∀ j : Fin (expanderBundleNumbers q r w.1),
              Finset (Fin (expanderWidths m a b w.1)) =>
                softBundleEmptyCount chv = (rest w).val)).card : ℝ)) := by
    intro k rest
    rw [← Finset.mul_prod_erase univ _ (mem_univ v0)]
    congr 1
    · rw [happly0 k rest]
    · rw [Finset.prod_subtype (univ.erase v0)
        (fun v => by simp [Finset.mem_erase] : ∀ v, v ∈ univ.erase v0 ↔ v ≠ v0)]
      apply Finset.prod_congr rfl
      intro w _
      have happw : (e.symm (k, rest)) w.1 = rest w := happly k rest w
      rw [happw]
  have hsplit := Fintype.sum_equiv e
    (fun u : ∀ v, Fin (expanderBundleNumbers q r v + 1) =>
      if ∀ v, 0 < (u v).val ↔ v ∈ X then
        (1/2:ℝ)^(48 * ∑ e' ∈ softBlockEdges E, ((u e'.1).val : ℝ) * ((u e'.2).val : ℝ)) *
          (∏ v, (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
            Finset (Fin (expanderWidths m a b v)) =>
              softBundleEmptyCount chv = (u v).val)).card : ℝ))) * f (u v0).val *
          g (fun w => u w.1)
      else 0)
    (fun p : Fin (expanderBundleNumbers q r v0 + 1) ×
        (∀ w : {w // w ≠ v0}, Fin (expanderBundleNumbers q r w.1 + 1)) =>
      if ∀ v, 0 < ((e.symm p) v).val ↔ v ∈ X then
        (1/2:ℝ)^(48 * ∑ e' ∈ softBlockEdges E,
            (((e.symm p) e'.1).val : ℝ) * (((e.symm p) e'.2).val : ℝ)) *
          (∏ v, (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
            Finset (Fin (expanderWidths m a b v)) =>
              softBundleEmptyCount chv = ((e.symm p) v).val)).card : ℝ))) *
            f ((e.symm p) v0).val *
          g (fun w => (e.symm p) w.1)
      else 0)
    (fun u => by rw [Equiv.symm_apply_apply])
  rw [hsplit, Fintype.sum_prod_type, Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro rest _
  by_cases hk : 0 < k.val ↔ v0 ∈ X
  · by_cases hrest : ∀ w : {w // w ≠ v0}, 0 < (rest w).val ↔ w.1 ∈ X
    · have hpatfull : ∀ v, 0 < ((e.symm (k, rest)) v).val ↔ v ∈ X :=
        (hpat k rest).mpr ⟨hk, hrest⟩
      have hgrest : g (fun w => (e.symm (k, rest)) w.1) = g rest :=
        congrArg g (funext fun w => happly k rest w)
      rw [ite_eq_left hpatfull, ite_eq_left hk, ite_eq_left hrest, hexp k rest hrest,
        hprod_split k rest, happly0 k rest, hgrest]
      unfold softRestWeight
      ring
    · rw [ite_eq_right (fun h => hrest ((hpat k rest).mp h).2), ite_eq_left hk, ite_eq_right hrest]
      simp
  · rw [ite_eq_right (fun h => hk ((hpat k rest).mp h).1), ite_eq_right hk]
    simp

/-- Factor a coupled sum whose summand splits over all four components. -/
theorem softCoupled_sum_split {Xtra : Type*} [Fintype Xtra]
    (A : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b) → ℝ)
    (C : Finset (ExpanderClauses E q r 48) → ℝ)
    (D : SoftFill m a b q r → ℝ)
    (Bf : Finset Xtra → ℝ) :
    (∑ x : SoftCoupled m a b q r E Xtra, A x.1 * C x.2.1 * D x.2.2.1 * Bf x.2.2.2) =
      (∑ ch, A ch) * (∑ Gc, C Gc) * (∑ g, D g) * (∑ e, Bf e) := by
  classical
  calc (∑ x : SoftCoupled m a b q r E Xtra, A x.1 * C x.2.1 * D x.2.2.1 * Bf x.2.2.2)
      = ∑ ch, ∑ Gc : Finset (ExpanderClauses E q r 48), ∑ g : SoftFill m a b q r,
          ∑ e : Finset Xtra, A ch * C Gc * D g * Bf e := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ ch, (A ch * (∑ Gc, C Gc) * (∑ g, D g) * (∑ e, Bf e)) := by
        apply sum_congr rfl
        intro ch _
        calc (∑ Gc : Finset (ExpanderClauses E q r 48), ∑ g : SoftFill m a b q r,
              ∑ e : Finset Xtra, A ch * C Gc * D g * Bf e)
            = ∑ Gc : Finset (ExpanderClauses E q r 48), ∑ g : SoftFill m a b q r,
                (A ch * C Gc * D g) * (∑ e : Finset Xtra, Bf e) := by
              apply sum_congr rfl
              intro Gc _
              apply sum_congr rfl
              intro g _
              rw [Finset.mul_sum]
          _ = ∑ Gc : Finset (ExpanderClauses E q r 48),
                (A ch * C Gc * (∑ e : Finset Xtra, Bf e)) * (∑ g : SoftFill m a b q r, D g) := by
              apply sum_congr rfl
              intro Gc _
              rw [Finset.mul_sum]
              apply sum_congr rfl
              intro g _
              ring
          _ = (A ch * (∑ e : Finset Xtra, Bf e) * (∑ g : SoftFill m a b q r, D g)) *
                (∑ Gc : Finset (ExpanderClauses E q r 48), C Gc) := by
              rw [Finset.mul_sum]
              apply sum_congr rfl
              intro Gc _
              ring
          _ = (A ch * (∑ Gc, C Gc) * (∑ g, D g) * (∑ e, Bf e)) := by ring
    _ = (∑ ch, A ch) * (∑ Gc, C Gc) * (∑ g, D g) * (∑ e, Bf e) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]

/-- Factor a coupled sum against the status weight, with a joint
choice-fill factor and a factor depending on choices, clauses, and extras. -/
theorem softWeightX_sum_chg {Xtra : Type*} [Fintype Xtra] [DecidableEq Xtra]
    (X : Finset (Fin m ⊕ Fin m)) (goodExtra : Finset (Finset Xtra))
    (Φ : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b) →
      SoftFill m a b q r → ℝ)
    (Ψ : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b) →
      Finset (ExpanderClauses E q r 48) → Finset Xtra → ℝ) :
    (∑ x : SoftCoupled m a b q r E Xtra,
      softWeightX (E:=E) X goodExtra x * Φ x.1 x.2.2.1 * Ψ x.1 x.2.1 x.2.2.2) =
      ∑ ch, ((1/2:ℝ)^((softForcedSet E ch).card) * (if softStatusOf ch = X then 1 else 0)) *
        (∑ g, Φ ch g) * (∑ Gc, ∑ e, (if e ∈ goodExtra then (1:ℝ) else 0) * Ψ ch Gc e) := by
  classical
  simp_rw [softWeightX_and_split]
  calc (∑ x : SoftCoupled m a b q r E Xtra,
        (((1/2:ℝ)^((softForcedSet E x.1).card) * (if softStatusOf x.1 = X then 1 else 0)) *
          (if x.2.2.2 ∈ goodExtra then 1 else 0)) * Φ x.1 x.2.2.1 * Ψ x.1 x.2.1 x.2.2.2)
      = ∑ ch, ∑ Gc : Finset (ExpanderClauses E q r 48), ∑ g : SoftFill m a b q r,
          ∑ e : Finset Xtra, (((1/2:ℝ)^((softForcedSet E ch).card) *
            (if softStatusOf ch = X then 1 else 0)) *
            (if e ∈ goodExtra then 1 else 0)) * Φ ch g * Ψ ch Gc e := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ ch, ((1/2:ℝ)^((softForcedSet E ch).card) * (if softStatusOf ch = X then 1 else 0)) *
          (∑ g, Φ ch g) * (∑ Gc, ∑ e, (if e ∈ goodExtra then (1:ℝ) else 0) * Ψ ch Gc e) := by
        apply sum_congr rfl
        intro ch _
        set wt : ℝ := (1/2:ℝ)^((softForcedSet E ch).card) *
          (if softStatusOf ch = X then 1 else 0) with hwt
        calc (∑ Gc : Finset (ExpanderClauses E q r 48), ∑ g : SoftFill m a b q r,
              ∑ e : Finset Xtra, (wt * (if e ∈ goodExtra then 1 else 0)) * Φ ch g * Ψ ch Gc e)
            = ∑ Gc : Finset (ExpanderClauses E q r 48), ∑ e : Finset Xtra,
                ((wt * (if e ∈ goodExtra then 1 else 0)) * Ψ ch Gc e) * (∑ g, Φ ch g) := by
              apply sum_congr rfl
              intro Gc _
              rw [Finset.sum_comm]
              apply sum_congr rfl
              intro e _
              rw [Finset.mul_sum]
              apply sum_congr rfl
              intro g _
              ring
          _ = (∑ Gc : Finset (ExpanderClauses E q r 48), ∑ e : Finset Xtra,
                (wt * (if e ∈ goodExtra then 1 else 0)) * Ψ ch Gc e) * (∑ g, Φ ch g) := by
              rw [Finset.sum_mul]
              apply sum_congr rfl
              intro Gc _
              rw [Finset.sum_mul]
          _ = wt * (∑ g, Φ ch g) *
                (∑ Gc, ∑ e, (if e ∈ goodExtra then (1:ℝ) else 0) * Ψ ch Gc e) := by
              have hfact : ∀ Gc : Finset (ExpanderClauses E q r 48),
                  (∑ e : Finset Xtra, (wt * (if e ∈ goodExtra then 1 else 0)) * Ψ ch Gc e) =
                    wt * (∑ e : Finset Xtra, (if e ∈ goodExtra then (1:ℝ) else 0) * Ψ ch Gc e) := by
                intro Gc
                rw [Finset.mul_sum]
                apply sum_congr rfl
                intro e _
                ring
              rw [Finset.sum_congr rfl (fun Gc _ => hfact Gc), ← Finset.mul_sum]
              ring

/-- Factor a coupled sum against the status weight with split factors. -/
theorem softWeightX_sum_split {Xtra : Type*} [Fintype Xtra] [DecidableEq Xtra]
    (X : Finset (Fin m ⊕ Fin m)) (goodExtra : Finset (Finset Xtra))
    (A : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b) → ℝ)
    (C : Finset (ExpanderClauses E q r 48) → ℝ)
    (D : SoftFill m a b q r → ℝ)
    (Bf : Finset Xtra → ℝ) :
    (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
        A x.1 * C x.2.1 * D x.2.2.1 * Bf x.2.2.2) =
      (∑ ch, softWp (E:=E) X ch * A ch) * (∑ Gc, C Gc) * (∑ g, D g) *
        (∑ e, (if e ∈ goodExtra then Bf e else 0)) := by
  classical
  have h := softCoupled_sum_split (A := fun ch => ((1/2:ℝ)^((softForcedSet E ch).card) *
      (if softStatusOf ch = X then 1 else 0)) * A ch) (C := C) (D := D)
    (Bf := fun e => (if e ∈ goodExtra then (1:ℝ) else 0) * Bf e)
  have hsum_e : (∑ e : Finset Xtra, (if e ∈ goodExtra then (1:ℝ) else 0) * Bf e) =
      ∑ e : Finset Xtra, (if e ∈ goodExtra then Bf e else 0) := by
    apply sum_congr rfl
    intro e _
    by_cases he : e ∈ goodExtra <;> simp [he]
  rw [hsum_e] at h
  unfold softWp
  rw [← h]
  simp_rw [softWeightX_and_split]
  apply sum_congr rfl
  intro x _
  ring

theorem sum_fin_eq_sum_range_ite {n : ℕ} (G : ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ k : Fin (n+1), (if P k.val then G k.val else 0)) =
      ∑ k ∈ range (n+1), (if P k then G k else 0) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if P k then G k else 0) (n+1)]

theorem softBadFiber_card_eq {n w : ℕ} :
    (∑ k ∈ range (n+1), (((univ.filter (fun f : Fin n → Finset (Fin w) =>
      softBundleEmptyCount f = k)).card : ℝ)) * (if 0 < k then (1:ℝ) else 0)) =
      ((badBlockSelections n w).card : ℝ) := by
  classical
  rw [badBlockSelections_eq,
    ← sum_emptyCount_eq_sum_fiber (fun k => if 0 < k then (1:ℝ) else 0),
    ← Finset.sum_filter]
  simp [Finset.sum_const, nsmul_eq_mul]

theorem softBlockFiber_bundle_sum {n w k : ℕ} (hw : 0 < w) (hk : k ≤ n) :
    (∑ f ∈ univ.filter (fun f : Fin n → Finset (Fin w) =>
      softBundleEmptyCount f = k), bundleBlockSize f) =
      (((univ.filter (fun f : Fin n → Finset (Fin w) =>
        softBundleEmptyCount f = k)).card : ℝ)) * (((n:ℝ) - k) * softNonemptyMean w) := by
  classical
  have hcard0 : ((univ.filter (fun f : Fin n → Finset (Fin w) =>
      softBundleEmptyCount f = k)).card : ℝ) ≠ 0 := by
    obtain ⟨f0, hf0⟩ := softBundleEmptyCount_choice hk hw
    have hpos : 0 < (univ.filter (fun f : Fin n → Finset (Fin w) =>
        softBundleEmptyCount f = k)).card :=
      card_pos.mpr ⟨f0, mem_filter.mpr ⟨mem_univ _, hf0⟩⟩
    exact_mod_cast hpos.ne'
  have hmean := softBlockFiber_mean (hb := False) (n := n) (w := w) k hw hk
  have hfun : (fun f : Fin n → Finset (Fin w) =>
      ∑ j, if False ∧ f j = ∅ then softNonemptyMean w else ((f j).card : ℝ)) =
      bundleBlockSize := by
    funext f
    simp [bundleBlockSize]
  rw [hfun] at hmean
  rw [ite_eq_right not_false] at hmean
  have hfilter : (univ.filter (fun f : Fin n → Finset (Fin w) =>
      (univ.filter (fun i => f i = ∅)).card = k)) =
      univ.filter (fun f : Fin n → Finset (Fin w) => softBundleEmptyCount f = k) := rfl
  rw [hfilter] at hmean
  unfold countMean at hmean
  rw [← hmean]
  exact (mul_div_cancel₀ _ hcard0).symm

theorem softBadFiber_center_sum_eq {n w : ℕ} (hw : 0 < w) :
    (∑ k ∈ range (n+1), (((univ.filter (fun f : Fin n → Finset (Fin w) =>
      softBundleEmptyCount f = k)).card : ℝ)) *
        (if 0 < k then (((n:ℝ) - k) * softNonemptyMean w) else 0)) =
      ((badBlockSelections n w).card : ℝ) *
        countMean (badBlockSelections n w) bundleBlockSize := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    have hbad : badBlockSelections 0 w = ∅ := by
      rw [badBlockSelections_eq]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      have hκle : softBundleEmptyCount f ≤ 0 := by
        unfold softBundleEmptyCount
        calc (emptyBundleIndices f).card ≤ (univ : Finset (Fin 0)).card := card_le_univ _
          _ = 0 := by simp
      have hpos : 0 < softBundleEmptyCount f := (mem_filter.mp hf).2
      omega
    rw [hbad]
    simp
  · have hn1 : 0 < n := Nat.pos_of_ne_zero hn0
    have hle : ∀ f : Fin n → Finset (Fin w), softBundleEmptyCount f ≤ n := by
      intro f
      unfold softBundleEmptyCount
      calc (emptyBundleIndices f).card ≤ (univ : Finset (Fin n)).card := card_le_univ _
        _ = n := by simp
    have hgroup : (∑ f ∈ badBlockSelections n w, bundleBlockSize f) =
        ∑ k ∈ range (n+1), (((univ.filter (fun f : Fin n → Finset (Fin w) =>
          softBundleEmptyCount f = k)).card : ℝ)) *
            (if 0 < k then (((n:ℝ) - k) * softNonemptyMean w) else 0) := by
      rw [badBlockSelections_eq, Finset.sum_filter]
      rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin n → Finset (Fin w))))
        (t := range (n+1)) (g := fun f => softBundleEmptyCount f)
        (fun f _ => mem_range.mpr (Nat.lt_succ_of_le (hle f)))]
      apply sum_congr rfl
      intro k _
      by_cases hk : 0 < k
      · rw [ite_eq_left hk]
        have hterm : ∀ f ∈ univ.filter (fun f : Fin n → Finset (Fin w) =>
            softBundleEmptyCount f = k),
            (if 0 < softBundleEmptyCount f then bundleBlockSize f else 0) =
              bundleBlockSize f := by
          intro f hf
          rw [ite_eq_left (by rw [(mem_filter.mp hf).2]; exact hk)]
        rw [Finset.sum_congr rfl hterm]
        have hklen : k ≤ n := by
          have hk2 := mem_range.mp (by assumption : k ∈ range (n+1))
          omega
        exact softBlockFiber_bundle_sum hw hklen
      · rw [ite_eq_right hk, mul_zero]
        apply sum_eq_zero
        intro f hf
        rw [(mem_filter.mp hf).2, ite_eq_right hk]
    have hcardpos : 0 < (badBlockSelections n w).card := by
      have hmem : (fun _ : Fin n => (∅ : Finset (Fin w))) ∈ badBlockSelections n w := by
        rw [badBlockSelections_eq, mem_filter]
        refine ⟨mem_univ _, ?_⟩
        have heq : softBundleEmptyCount (fun _ : Fin n => (∅ : Finset (Fin w))) = n := by
          unfold softBundleEmptyCount emptyBundleIndices
          simp
        rw [heq]
        exact hn1
      exact card_pos.mpr ⟨_, hmem⟩
    have hcardne : ((badBlockSelections n w).card : ℝ) ≠ 0 := by
      exact_mod_cast hcardpos.ne'
    rw [← hgroup]
    unfold countMean
    exact (mul_div_cancel₀ _ hcardne).symm

theorem sum_finset_card_sub_sq {α : Type*} [Fintype α] [DecidableEq α] :
    (∑ s : Finset α, ((s.card : ℝ) - (Fintype.card α : ℝ)/2)^2) =
      (2:ℝ)^(Fintype.card α) * ((Fintype.card α : ℝ)/4) := by
  classical
  have h := countVariance_univ_subsets (V := α)
  rw [countMean_univ_subsets] at h
  unfold countSecondMoment countMean at h
  rw [Finset.card_univ, Fintype.card_finset] at h
  push_cast at h
  have hne : ((2:ℝ)^(Fintype.card α)) ≠ 0 := by positivity
  rw [div_eq_iff hne] at h
  rw [h]
  ring

/-- Split-factor coupled sum with the weight grouped as one factor. -/
theorem softWeightX_sum_split' {Xtra : Type*} [Fintype Xtra] [DecidableEq Xtra]
    (X : Finset (Fin m ⊕ Fin m)) (goodExtra : Finset (Finset Xtra))
    (A : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b) → ℝ)
    (C : Finset (ExpanderClauses E q r 48) → ℝ)
    (D : SoftFill m a b q r → ℝ)
    (Bf : Finset Xtra → ℝ) :
    (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
        (A x.1 * C x.2.1 * D x.2.2.1 * Bf x.2.2.2)) =
      (∑ ch, softWp (E:=E) X ch * A ch) * (∑ Gc, C Gc) * (∑ g, D g) *
        (∑ e, (if e ∈ goodExtra then Bf e else 0)) := by
  classical
  have hform : ∀ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
        (A x.1 * C x.2.1 * D x.2.2.1 * Bf x.2.2.2) =
      softWeightX (E:=E) X goodExtra x * A x.1 * C x.2.1 * D x.2.2.1 * Bf x.2.2.2 :=
    fun x => by ring
  rw [Finset.sum_congr rfl (fun x _ => hform x)]
  exact softWeightX_sum_split X goodExtra A C D Bf

/-- Coupled sum with a joint choice-fill factor, against the status weight. -/
theorem softWeightX_sum_chg_one {Xtra : Type*} [Fintype Xtra] [DecidableEq Xtra]
    (X : Finset (Fin m ⊕ Fin m)) (goodExtra : Finset (Finset Xtra))
    (Φ : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b) →
      SoftFill m a b q r → ℝ) :
    (∑ x : SoftCoupled m a b q r E Xtra,
      softWeightX (E:=E) X goodExtra x * Φ x.1 x.2.2.1) =
      (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) * (goodExtra.card : ℝ) *
        ∑ ch, softWp (E:=E) X ch * (∑ g, Φ ch g) := by
  classical
  calc (∑ x : SoftCoupled m a b q r E Xtra,
        softWeightX (E:=E) X goodExtra x * Φ x.1 x.2.2.1)
      = ∑ x : SoftCoupled m a b q r E Xtra,
          softWeightX (E:=E) X goodExtra x * Φ x.1 x.2.2.1 * (1:ℝ) := by
        apply sum_congr rfl
        intro x _
        ring
    _ = ∑ ch, ((1/2:ℝ)^((softForcedSet E ch).card) * (if softStatusOf ch = X then 1 else 0)) *
          (∑ g, Φ ch g) * (∑ Gc, ∑ e, (if e ∈ goodExtra then (1:ℝ) else 0) * (1:ℝ)) :=
        softWeightX_sum_chg X goodExtra Φ (fun _ _ _ => (1:ℝ))
    _ = (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) * (goodExtra.card : ℝ) *
          ∑ ch, softWp (E:=E) X ch * (∑ g, Φ ch g) := by
        have hGc : ∀ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
            (∑ Gc : Finset (ExpanderClauses E q r 48),
              ∑ e : Finset Xtra, (if e ∈ goodExtra then (1:ℝ) else 0) * (1:ℝ)) =
              (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) * (goodExtra.card : ℝ) := by
          intro ch
          simp only [mul_one, sum_goodExtra_indicator, Finset.sum_const, Finset.card_univ,
            Fintype.card_finset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [Finset.sum_congr rfl (fun ch _ => by rw [hGc ch] :
          ∀ ch ∈ (univ : Finset (BlockBundlePick (expanderBundleNumbers q r)
            (expanderWidths m a b))),
            ((1/2:ℝ)^((softForcedSet E ch).card) * (if softStatusOf ch = X then 1 else 0)) *
              (∑ g, Φ ch g) * (∑ Gc, ∑ e, (if e ∈ goodExtra then (1:ℝ) else 0) * (1:ℝ)) =
            ((1/2:ℝ)^((softForcedSet E ch).card) * (if softStatusOf ch = X then 1 else 0)) *
              (∑ g, Φ ch g) *
              ((2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) * (goodExtra.card : ℝ)))]
        unfold softWp
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ch _
        ring

theorem softMF_mean_fiber (hw : ∀ v, 0 < expanderWidths m a b v)
    (X : Finset (Fin m ⊕ Fin m)) :
    (∑ ch ∈ (Finset.univ : Finset (BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b))), softWp (E:=E) X ch *
      softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch) =
      (∑ ch ∈ (Finset.univ : Finset (BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b))), softWp (E:=E) X ch) *
        expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X) := by
  classical
  set B := defectsInStatus (softBlockEdges E) X with hB
  set I := isolatedBadBlocks (softBlockEdges E) X with hI
  have step1 : (∑ ch ∈ (Finset.univ : Finset (BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b))), softWp (E:=E) X ch * softMF (a:=a) (b:=b) (q:=q) (r:=r) B ch) =
      ∑ u : ∀ v, Fin (expanderBundleNumbers q r v + 1),
        (if ∀ v, 0 < (u v).val ↔ v ∈ X then
          (1/2:ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) *
            (∏ v, (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
              Finset (Fin (expanderWidths m a b v)) =>
                softBundleEmptyCount chv = (u v).val)).card : ℝ))) *
            softCodeCenter (a:=a) (b:=b) (q:=q) (r:=r) B u
         else 0) := by
    rw [softWp_fiber_sum X (Φ := fun ch => softMF (q:=q) (r:=r) B ch)]
    apply sum_congr rfl
    intro u _
    by_cases hpat : ∀ v, 0 < (u v).val ↔ v ∈ X
    · rw [ite_eq_left hpat, ite_eq_left hpat, softMF_fiber_sum hw B u, softFiber_card_eq_prod u]
      ring
    · rw [ite_eq_right hpat, ite_eq_right hpat]
  have htotal : (∑ ch ∈ (Finset.univ : Finset (BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b))), softWp (E:=E) X ch) =
      ∑ u : ∀ v, Fin (expanderBundleNumbers q r v + 1),
        (if ∀ v, 0 < (u v).val ↔ v ∈ X then
          (1/2:ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) *
            (∏ v, (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
              Finset (Fin (expanderWidths m a b v)) =>
                softBundleEmptyCount chv = (u v).val)).card : ℝ)))
         else 0) := by
    have h := softWp_sum_kappa (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) X (fun _ => (1:ℝ))
    simpa using h
  have step2 : ∀ u : ∀ v, Fin (expanderBundleNumbers q r v + 1),
      (if ∀ v, 0 < (u v).val ↔ v ∈ X then
        (1/2:ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) *
          (∏ v, (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
            Finset (Fin (expanderWidths m a b v)) =>
              softBundleEmptyCount chv = (u v).val)).card : ℝ))) *
          softCodeCenter (a:=a) (b:=b) (q:=q) (r:=r) B u
       else 0) =
      ∑ v, (if ∀ w, 0 < (u w).val ↔ w ∈ X then
        (1/2:ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) *
          (∏ w', (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r w'),
            Finset (Fin (expanderWidths m a b w')) =>
              softBundleEmptyCount chv = (u w').val)).card : ℝ))) *
          softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) B v (u v).val
       else 0) := by
    intro u
    by_cases hpat : ∀ v, 0 < (u v).val ↔ v ∈ X
    · simp only [ite_eq_left hpat]
      unfold softCodeCenter
      rw [Finset.mul_sum]
    · simp only [ite_eq_right hpat]
      simp
  rw [step1, Finset.sum_congr rfl (fun u _ => step2 u), Finset.sum_comm]
  have hblock : ∀ v, (∑ u : ∀ v', Fin (expanderBundleNumbers q r v' + 1),
      (if ∀ w, 0 < (u w).val ↔ w ∈ X then
        (1/2:ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) *
          (∏ w', (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r w'),
            Finset (Fin (expanderWidths m a b w')) =>
              softBundleEmptyCount chv = (u w').val)).card : ℝ))) *
          softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) B v (u v).val
       else 0)) =
      (∑ ch ∈ (Finset.univ : Finset (BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b))), softWp (E:=E) X ch) * softμ' (a:=a) (b:=b) (q:=q) (r:=r) I v := by
    intro v
    by_cases hvI : v ∈ I
    · have hvX : v ∈ X := (mem_sdiff.mp hvI).1
      have hvB : v ∉ B := (mem_sdiff.mp hvI).2
      have hpatk : ∀ k : Fin (expanderBundleNumbers q r v + 1),
          (0 < k.val ↔ v ∈ X) ↔ 0 < k.val := fun k => by simp [hvX]
      have hfact := softκ_factor_isolated (a:=a) (b:=b) (q:=q) (r:=r) hvI
        (f := fun k => softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) B v k)
        (g := fun _ => (1:ℝ))
      simp only [mul_one] at hfact
      have hfact1 := softκ_factor_isolated (a:=a) (b:=b) (q:=q) (r:=r) hvI
        (f := fun _ => (1:ℝ)) (g := fun _ => (1:ℝ))
      simp only [mul_one] at hfact1
      have hk1 : (∑ k : Fin (expanderBundleNumbers q r v + 1),
          (if 0 < k.val ↔ v ∈ X then
            (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
              Finset (Fin (expanderWidths m a b v)) =>
                softBundleEmptyCount chv = k.val)).card : ℝ)) *
              softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) B v k.val else 0)) =
          ((badBlockSelections (expanderBundleNumbers q r v)
            (expanderWidths m a b v)).card : ℝ) *
            softμ' (a:=a) (b:=b) (q:=q) (r:=r) I v := by
        have hcong1 : ∀ k : Fin (expanderBundleNumbers q r v + 1),
            (if 0 < k.val ↔ v ∈ X then
              (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
                Finset (Fin (expanderWidths m a b v)) =>
                  softBundleEmptyCount chv = k.val)).card : ℝ)) *
                softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) B v k.val else 0) =
              (if 0 < k.val then
                (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
                  Finset (Fin (expanderWidths m a b v)) =>
                    softBundleEmptyCount chv = k.val)).card : ℝ)) *
                  softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) B v k.val else 0) := by
          intro k
          by_cases hk0 : 0 < k.val
          · rw [ite_eq_left ((hpatk k).mpr hk0), ite_eq_left hk0]
          · rw [ite_eq_right (fun h => hk0 ((hpatk k).mp h)), ite_eq_right hk0]
        rw [Finset.sum_congr rfl (fun k _ => hcong1 k),
          sum_fin_eq_sum_range_ite
            (G := fun k => (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
              Finset (Fin (expanderWidths m a b v)) =>
                softBundleEmptyCount chv = k)).card : ℝ)) *
              softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) B v k)
            (P := fun k => 0 < k)]
        have hcent : ∀ k : ℕ, softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) B v k =
            ((expanderBundleNumbers q r v : ℝ) - k) *
              softNonemptyMean (expanderWidths m a b v) := by
          intro k
          unfold softBlockCenter
          rw [ite_eq_right hvB]
        have hterm1 : ∀ k ∈ range (expanderBundleNumbers q r v + 1),
            (if 0 < k then (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
              Finset (Fin (expanderWidths m a b v)) =>
                softBundleEmptyCount chv = k)).card : ℝ)) *
              (((expanderBundleNumbers q r v : ℝ) - k) *
                softNonemptyMean (expanderWidths m a b v)) else 0) =
              (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
                Finset (Fin (expanderWidths m a b v)) =>
                  softBundleEmptyCount chv = k)).card : ℝ)) *
                (if 0 < k then (((expanderBundleNumbers q r v : ℝ) - k) *
                  softNonemptyMean (expanderWidths m a b v)) else 0) := by
          intro k _
          by_cases hk : 0 < k <;> simp [hk]
        rw [Finset.sum_congr rfl (fun k _ => by rw [hcent k]),
          Finset.sum_congr rfl hterm1,
          softBadFiber_center_sum_eq (hw v), softμ'_mem hvI]
      have hk0 : (∑ k : Fin (expanderBundleNumbers q r v + 1),
          (if 0 < k.val ↔ v ∈ X then
            (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
              Finset (Fin (expanderWidths m a b v)) =>
                softBundleEmptyCount chv = k.val)).card : ℝ)) else 0)) =
          ((badBlockSelections (expanderBundleNumbers q r v)
            (expanderWidths m a b v)).card : ℝ) := by
        have hcong0 : ∀ k : Fin (expanderBundleNumbers q r v + 1),
            (if 0 < k.val ↔ v ∈ X then
              (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
                Finset (Fin (expanderWidths m a b v)) =>
                  softBundleEmptyCount chv = k.val)).card : ℝ)) else 0) =
              (if 0 < k.val then
                (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
                  Finset (Fin (expanderWidths m a b v)) =>
                    softBundleEmptyCount chv = k.val)).card : ℝ)) else 0) := by
          intro k
          by_cases hk0 : 0 < k.val
          · rw [ite_eq_left ((hpatk k).mpr hk0), ite_eq_left hk0]
          · rw [ite_eq_right (fun h => hk0 ((hpatk k).mp h)), ite_eq_right hk0]
        rw [Finset.sum_congr rfl (fun k _ => hcong0 k),
          sum_fin_eq_sum_range_ite
            (G := fun k => (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
              Finset (Fin (expanderWidths m a b v)) =>
                softBundleEmptyCount chv = k)).card : ℝ)))
            (P := fun k => 0 < k)]
        have hterm : ∀ k ∈ range (expanderBundleNumbers q r v + 1),
            (if 0 < k then (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
              Finset (Fin (expanderWidths m a b v)) =>
                softBundleEmptyCount chv = k)).card : ℝ)) else 0) =
              (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
                Finset (Fin (expanderWidths m a b v)) =>
                  softBundleEmptyCount chv = k)).card : ℝ)) *
                (if 0 < k then (1:ℝ) else 0) := by
          intro k _
          by_cases hk : 0 < k <;> simp [hk]
        rw [Finset.sum_congr rfl hterm, softBadFiber_card_eq]
      have hAcard : (∑ rest : ∀ w : {w // w ≠ v}, Fin (expanderBundleNumbers q r w.1 + 1),
          (if ∀ w : {w // w ≠ v}, 0 < (rest w).val ↔ w.1 ∈ X then
            softRestWeight (a:=a) (b:=b) (E:=E) v rest else 0)) *
          ((badBlockSelections (expanderBundleNumbers q r v)
            (expanderWidths m a b v)).card : ℝ) =
          ∑ ch ∈ (Finset.univ : Finset (BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b))), softWp (E:=E) X ch := by
        rw [← hk0, ← hfact1]
        exact htotal.symm
      rw [hfact, hk1]
      calc (∑ rest : ∀ w : {w // w ≠ v}, Fin (expanderBundleNumbers q r w.1 + 1),
            (if ∀ w : {w // w ≠ v}, 0 < (rest w).val ↔ w.1 ∈ X then
              softRestWeight (a:=a) (b:=b) (E:=E) v rest else 0)) *
            (((badBlockSelections (expanderBundleNumbers q r v)
              (expanderWidths m a b v)).card : ℝ) *
              softμ' (a:=a) (b:=b) (q:=q) (r:=r) I v)
          = ((∑ rest : ∀ w : {w // w ≠ v}, Fin (expanderBundleNumbers q r w.1 + 1),
              (if ∀ w : {w // w ≠ v}, 0 < (rest w).val ↔ w.1 ∈ X then
                softRestWeight (a:=a) (b:=b) (E:=E) v rest else 0)) *
              ((badBlockSelections (expanderBundleNumbers q r v)
                (expanderWidths m a b v)).card : ℝ)) *
              softμ' (a:=a) (b:=b) (q:=q) (r:=r) I v := by ring
        _ = (∑ ch ∈ (Finset.univ : Finset (BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b))), softWp (E:=E) X ch) * softμ' (a:=a) (b:=b) (q:=q) (r:=r) I v := by
            rw [hAcard]
    · have hμv : softμ' (a:=a) (b:=b) (q:=q) (r:=r) I v =
          (expanderBundleNumbers q r v : ℝ) *
            softNonemptyMean (expanderWidths m a b v) := by
        rw [softμ'_notMem hvI, softExpanderMeanGood_eq hw v]
      by_cases hvB : v ∈ B
      · have hcentconst : ∀ k : ℕ, softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) B v k =
            (expanderBundleNumbers q r v : ℝ) *
              softNonemptyMean (expanderWidths m a b v) := by
          intro k
          unfold softBlockCenter
          rw [ite_eq_left hvB]
        simp only [hcentconst]
        rw [hμv, htotal, Finset.sum_mul]
        apply sum_congr rfl
        intro u _
        by_cases hpat : ∀ w, 0 < (u w).val ↔ w ∈ X <;> simp [hpat]
      · have hvX : v ∉ X := by
          intro hvx
          have hunion := isolatedBadBlocks_union_defects (softBlockEdges E) X
          rw [← hI, ← hB] at hunion
          have hvmem : v ∈ I ∪ B := by
            rw [hunion]
            exact hvx
          rcases mem_union.mp hvmem with h | h
          · exact hvI h
          · exact hvB h
        have hterm : ∀ u : ∀ v', Fin (expanderBundleNumbers q r v' + 1),
            (if ∀ w, 0 < (u w).val ↔ w ∈ X then
              (1/2:ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) *
                (∏ w', (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r w'),
                  Finset (Fin (expanderWidths m a b w')) =>
                    softBundleEmptyCount chv = (u w').val)).card : ℝ))) *
                softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) B v (u v).val
             else 0) =
            (if ∀ w, 0 < (u w).val ↔ w ∈ X then
              (1/2:ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) *
                (∏ w', (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r w'),
                  Finset (Fin (expanderWidths m a b w')) =>
                    softBundleEmptyCount chv = (u w').val)).card : ℝ))) *
                ((expanderBundleNumbers q r v : ℝ) *
                  softNonemptyMean (expanderWidths m a b v))
             else 0) := by
          intro u
          by_cases hpat : ∀ w, 0 < (u w).val ↔ w ∈ X
          · have hval0 : (u v).val = 0 :=
              Nat.eq_zero_of_not_pos (fun hpos => hvX ((hpat v).mp hpos))
            rw [ite_eq_left hpat, ite_eq_left hpat, hval0]
            unfold softBlockCenter
            rw [ite_eq_right hvB]
            simp
          · rw [ite_eq_right hpat, ite_eq_right hpat]
        rw [Finset.sum_congr rfl (fun u _ => hterm u), hμv, htotal, Finset.sum_mul]
        apply sum_congr rfl
        intro u _
        by_cases hpat : ∀ w, 0 < (u w).val ↔ w ∈ X <;> simp [hpat]
  rw [Finset.sum_congr rfl (fun v _ => hblock v), ← Finset.mul_sum, softμ'_sum]

theorem softWp_center_sub_eq_zero (hw : ∀ v, 0 < expanderWidths m a b v)
    {X : Finset (Fin m ⊕ Fin m)} {v : Fin m ⊕ Fin m}
    (hv : v ∉ isolatedBadBlocks (softBlockEdges E) X)
    (ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b)) :
    softWp (E:=E) X ch *
      (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
        (softEmptyCounts ch v) -
      softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v) = 0 := by
  classical
  by_cases hsupp : softWp (E:=E) X ch = 0
  · rw [hsupp, zero_mul]
  have hstat : softStatusOf ch = X := by
    by_contra hne
    apply hsupp
    unfold softWp
    rw [ite_eq_right hne, mul_zero]
  have hgood : expanderMeanGood a b q r v =
      (expanderBundleNumbers q r v : ℝ) * softNonemptyMean (expanderWidths m a b v) := by
    unfold expanderMeanGood
    rw [countMean_goodBlock _ (hw v), softNonemptyMean_eq]
    ring
  rw [softμ'_notMem hv, hgood]
  by_cases hvB : v ∈ defectsInStatus (softBlockEdges E) X
  · unfold softBlockCenter
    rw [ite_eq_left hvB, sub_self, mul_zero]
  · have hvX : v ∉ X := by
      intro hvX
      have hmem : v ∈ X \ defectsInStatus (softBlockEdges E) X :=
        Finset.mem_sdiff.mpr ⟨hvX, hvB⟩
      exact hv hmem
    have hκ : softEmptyCounts ch v = 0 := by
      have h := softStatusOf_pos_iff ch v
      rw [hstat] at h
      exact Nat.eq_zero_of_not_pos (fun hpos => hvX (h.mp hpos))
    unfold softBlockCenter
    rw [ite_eq_right hvB, hκ]
    simp

theorem softBadFiber_center_sub_sum_eq_zero (hw : ∀ v, 0 < expanderWidths m a b v)
    {X : Finset (Fin m ⊕ Fin m)} {v : Fin m ⊕ Fin m}
    (hvI : v ∈ isolatedBadBlocks (softBlockEdges E) X) :
    (∑ k : Fin (expanderBundleNumbers q r v + 1),
      (if 0 < k.val ↔ v ∈ X then
        (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
          Finset (Fin (expanderWidths m a b v)) =>
            softBundleEmptyCount chv = k.val)).card : ℝ)) *
          (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v k.val -
            softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v)
        else 0)) = 0 := by
  classical
  have hvX : v ∈ X := (Finset.mem_sdiff.mp hvI).1
  have hvB : v ∉ defectsInStatus (softBlockEdges E) X := (Finset.mem_sdiff.mp hvI).2
  have hpatk : ∀ k : Fin (expanderBundleNumbers q r v + 1),
      (0 < k.val ↔ v ∈ X) ↔ 0 < k.val := fun k => by simp [hvX]
  have hcent : ∀ k : ℕ, softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r)
        (defectsInStatus (softBlockEdges E) X) v k =
      ((expanderBundleNumbers q r v : ℝ) - k) * softNonemptyMean (expanderWidths m a b v) := by
    intro k
    unfold softBlockCenter
    rw [ite_eq_right hvB]
  have hμ : softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v =
      countMean (badBlockSelections (expanderBundleNumbers q r v)
        (expanderWidths m a b v)) bundleBlockSize := softμ'_mem hvI
  have hcong : ∀ k : Fin (expanderBundleNumbers q r v + 1),
      (if 0 < k.val ↔ v ∈ X then
        (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
          Finset (Fin (expanderWidths m a b v)) =>
            softBundleEmptyCount chv = k.val)).card : ℝ)) *
          (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v k.val -
            softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v) else 0) =
        (if 0 < k.val then
          (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
            Finset (Fin (expanderWidths m a b v)) =>
              softBundleEmptyCount chv = k.val)).card : ℝ)) *
            (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v k.val -
              softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v) else 0) := by
    intro k
    by_cases hk0 : 0 < k.val
    · rw [ite_eq_left ((hpatk k).mpr hk0), ite_eq_left hk0]
    · rw [ite_eq_right (fun h => hk0 ((hpatk k).mp h)), ite_eq_right hk0]
  rw [Finset.sum_congr rfl (fun k _ => hcong k),
    sum_fin_eq_sum_range_ite
      (G := fun k => (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
        Finset (Fin (expanderWidths m a b v)) =>
          softBundleEmptyCount chv = k)).card : ℝ)) *
        (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v k -
          softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v))
      (P := fun k => 0 < k)]
  have hterm : ∀ k ∈ range (expanderBundleNumbers q r v + 1),
      (if 0 < k then (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
        Finset (Fin (expanderWidths m a b v)) =>
          softBundleEmptyCount chv = k)).card : ℝ)) *
        (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v k -
          softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v) else 0) =
        (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
          Finset (Fin (expanderWidths m a b v)) =>
            softBundleEmptyCount chv = k)).card : ℝ)) *
          (if 0 < k then (((expanderBundleNumbers q r v : ℝ) - k) *
            softNonemptyMean (expanderWidths m a b v)) else 0) -
        countMean (badBlockSelections (expanderBundleNumbers q r v)
          (expanderWidths m a b v)) bundleBlockSize *
          ((((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
            Finset (Fin (expanderWidths m a b v)) =>
              softBundleEmptyCount chv = k)).card : ℝ)) * (if 0 < k then (1:ℝ) else 0)) := by
    intro k _
    by_cases hk : 0 < k
    · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk, hcent k, hμ]
      ring
    · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right hk]
      simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    softBadFiber_center_sum_eq (hw v), softBadFiber_card_eq]
  ring

theorem softBadFiber_center_sq_fin_le (hw : ∀ v, 0 < expanderWidths m a b v)
    (hnb : ∀ v, expanderBundleNumbers q r v ≤ 710 * 2^(expanderWidths m a b v))
    {X : Finset (Fin m ⊕ Fin m)} {v : Fin m ⊕ Fin m}
    (hvI : v ∈ isolatedBadBlocks (softBlockEdges E) X) :
    (∑ k : Fin (expanderBundleNumbers q r v + 1),
      (if 0 < k.val ↔ v ∈ X then
        (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
          Finset (Fin (expanderWidths m a b v)) =>
            softBundleEmptyCount chv = k.val)).card : ℝ)) *
          (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v k.val -
            softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v)^2
        else 0)) ≤
      ((badBlockSelections (expanderBundleNumbers q r v)
        (expanderWidths m a b v)).card : ℝ) * (711^2 * ((expanderWidths m a b v : ℝ))^2) := by
  classical
  have hvX : v ∈ X := (Finset.mem_sdiff.mp hvI).1
  have hvB : v ∉ defectsInStatus (softBlockEdges E) X := (Finset.mem_sdiff.mp hvI).2
  have hpatk : ∀ k : Fin (expanderBundleNumbers q r v + 1),
      (0 < k.val ↔ v ∈ X) ↔ 0 < k.val := fun k => by simp [hvX]
  have hcent : ∀ k : ℕ, softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r)
        (defectsInStatus (softBlockEdges E) X) v k =
      ((expanderBundleNumbers q r v : ℝ) - k) * softNonemptyMean (expanderWidths m a b v) := by
    intro k
    unfold softBlockCenter
    rw [ite_eq_right hvB]
  have hμ : softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v =
      countMean (badBlockSelections (expanderBundleNumbers q r v)
        (expanderWidths m a b v)) bundleBlockSize := softμ'_mem hvI
  have hcong : ∀ k : Fin (expanderBundleNumbers q r v + 1),
      (if 0 < k.val ↔ v ∈ X then
        (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
          Finset (Fin (expanderWidths m a b v)) =>
            softBundleEmptyCount chv = k.val)).card : ℝ)) *
          (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v k.val -
            softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v)^2 else 0) =
        (if 0 < k.val then
          (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
            Finset (Fin (expanderWidths m a b v)) =>
              softBundleEmptyCount chv = k.val)).card : ℝ)) *
            (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v k.val -
              softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v)^2 else 0) := by
    intro k
    by_cases hk0 : 0 < k.val
    · rw [ite_eq_left ((hpatk k).mpr hk0), ite_eq_left hk0]
    · rw [ite_eq_right (fun h => hk0 ((hpatk k).mp h)), ite_eq_right hk0]
  rw [Finset.sum_congr rfl (fun k _ => hcong k),
    sum_fin_eq_sum_range_ite
      (G := fun k => (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
        Finset (Fin (expanderWidths m a b v)) =>
          softBundleEmptyCount chv = k)).card : ℝ)) *
        (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v k -
          softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v)^2)
      (P := fun k => 0 < k)]
  have hterm : ∀ k ∈ range (expanderBundleNumbers q r v + 1),
      (if 0 < k then (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
        Finset (Fin (expanderWidths m a b v)) =>
          softBundleEmptyCount chv = k)).card : ℝ)) *
        (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v k -
          softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v)^2 else 0) =
        (if 0 < k then (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
          Finset (Fin (expanderWidths m a b v)) =>
            softBundleEmptyCount chv = k)).card : ℝ)) *
          ((((expanderBundleNumbers q r v : ℝ) - k) *
              softNonemptyMean (expanderWidths m a b v) -
            countMean (badBlockSelections (expanderBundleNumbers q r v)
              (expanderWidths m a b v)) bundleBlockSize)^2) else 0) := by
    intro k _
    by_cases hk : 0 < k
    · rw [ite_eq_left hk, ite_eq_left hk, hcent k, hμ]
    · rw [ite_eq_right hk, ite_eq_right hk]
  rw [Finset.sum_congr rfl hterm]
  exact softBadFiber_center_sq_le (hw v) (hnb v)

theorem softChCenter_movement_le (hw : ∀ v, 0 < expanderWidths m a b v)
    (hnb : ∀ v, expanderBundleNumbers q r v ≤ 710 * 2^(expanderWidths m a b v))
    (X : Finset (Fin m ⊕ Fin m)) :
    (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
      softWp (E:=E) X ch * (softChCenter (a:=a) (b:=b) (q:=q) (r:=r)
        (defectsInStatus (softBlockEdges E) X) ch -
        expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X))^2) ≤
    (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
      softWp (E:=E) X ch) *
      (711^2 * ∑ v ∈ isolatedBadBlocks (softBlockEdges E) X,
        ((expanderWidths m a b v : ℝ))^2) := by
  classical
  set W : ℝ := ∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
    softWp (E:=E) X ch with hW
  have hM : expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X) =
      ∑ v, softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v :=
    (softμ'_sum _).symm
  have hdecomp : ∀ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
      softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch -
        expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X) =
      ∑ v, (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
          (softEmptyCounts ch v) -
        softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v) := by
    intro ch
    unfold softChCenter
    rw [hM, Finset.sum_sub_distrib]
  have hsq : ∀ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
      (∑ v, (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
          (softEmptyCounts ch v) -
        softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v))^2 =
      ∑ v, ∑ w, (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
          (softEmptyCounts ch v) -
        softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v) *
        (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) w
          (softEmptyCounts ch w) -
        softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) w) := by
    intro ch
    rw [pow_two, Finset.sum_mul_sum]
  have hstep : (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
        softWp (E:=E) X ch * (softChCenter (a:=a) (b:=b) (q:=q) (r:=r)
          (defectsInStatus (softBlockEdges E) X) ch -
          expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X))^2) =
      ∑ v, ∑ w, ∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
        softWp (E:=E) X ch *
          ((softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
              (softEmptyCounts ch v) -
            softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v) *
          (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) w
              (softEmptyCounts ch w) -
            softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) w)) := by
    calc (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
          softWp (E:=E) X ch * (softChCenter (a:=a) (b:=b) (q:=q) (r:=r)
            (defectsInStatus (softBlockEdges E) X) ch -
            expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X))^2)
        = ∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
          ∑ v, ∑ w, softWp (E:=E) X ch *
            ((softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                (softEmptyCounts ch v) -
              softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v) *
            (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) w
                (softEmptyCounts ch w) -
              softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) w)) := by
          apply Finset.sum_congr rfl
          intro ch _
          rw [hdecomp ch, hsq ch, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro v _
          rw [Finset.mul_sum]
      _ = ∑ v, ∑ w, ∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
          softWp (E:=E) X ch *
            ((softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                (softEmptyCounts ch v) -
              softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v) *
            (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) w
                (softEmptyCounts ch w) -
              softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) w)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro v _
          exact Finset.sum_comm
  have hcross : ∀ v w : Fin m ⊕ Fin m, v ≠ w →
      (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
        softWp (E:=E) X ch *
          ((softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
              (softEmptyCounts ch v) -
            softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v) *
          (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) w
              (softEmptyCounts ch w) -
            softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) w))) = 0 := by
    intro v w hvw
    by_cases hvI : v ∈ isolatedBadBlocks (softBlockEdges E) X
    · have h1 : (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
          softWp (E:=E) X ch *
            ((softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                (softEmptyCounts ch v) -
              softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v) *
            (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) w
                (softEmptyCounts ch w) -
              softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) w))) =
        ∑ u : ∀ v', Fin (expanderBundleNumbers q r v' + 1),
          (if ∀ v', 0 < (u v').val ↔ v' ∈ X then
            (1/2:ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) *
              (∏ v', (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v'),
                Finset (Fin (expanderWidths m a b v')) =>
                  softBundleEmptyCount chv = (u v').val)).card : ℝ))) *
              ((softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                  (u v).val -
                softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v) *
              (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) w
                  (u w).val -
                softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) w))
           else 0) :=
        softWp_sum_kappa (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) X
          (fun u => (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
              (u v).val -
            softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v) *
            (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) w
              (u w).val -
            softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) w))
      have hFK : (∑ u : ∀ v', Fin (expanderBundleNumbers q r v' + 1),
            (if ∀ v', 0 < (u v').val ↔ v' ∈ X then
              (1/2:ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) *
                (∏ v', (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v'),
                  Finset (Fin (expanderWidths m a b v')) =>
                    softBundleEmptyCount chv = (u v').val)).card : ℝ))) *
                ((softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                    (u v).val -
                  softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v) *
                (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) w
                    (u w).val -
                  softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) w))
             else 0)) =
          ∑ u : ∀ v', Fin (expanderBundleNumbers q r v' + 1),
            (if ∀ v', 0 < (u v').val ↔ v' ∈ X then
              (1/2:ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) *
                (∏ v', (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v'),
                  Finset (Fin (expanderWidths m a b v')) =>
                    softBundleEmptyCount chv = (u v').val)).card : ℝ))) *
                (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                    (u v).val -
                  softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v) *
                (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) w
                    ((fun w' : {w' // w' ≠ v} => u w'.1) ⟨w, fun h => hvw h.symm⟩).val -
                  softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) w)
             else 0) := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases hpat : ∀ v', 0 < (u v').val ↔ v' ∈ X <;> simp [hpat] <;> ring
      refine (h1.trans (hFK.trans (softκ_factor_isolated (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) hvI
          (f := fun k => softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r)
            (defectsInStatus (softBlockEdges E) X) v k -
            softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v)
          (g := fun y => softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r)
            (defectsInStatus (softBlockEdges E) X) w (y ⟨w, fun h => hvw h.symm⟩).val -
            softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) w)))).trans ?_
      simp only [softBadFiber_center_sub_sum_eq_zero hw hvI, mul_zero]
    · by_cases hwI : w ∈ isolatedBadBlocks (softBlockEdges E) X
      · have h1 : (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
            softWp (E:=E) X ch *
              ((softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                  (softEmptyCounts ch v) -
                softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v) *
              (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) w
                  (softEmptyCounts ch w) -
                softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) w))) =
          ∑ u : ∀ v', Fin (expanderBundleNumbers q r v' + 1),
            (if ∀ v', 0 < (u v').val ↔ v' ∈ X then
              (1/2:ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) *
                (∏ v', (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v'),
                  Finset (Fin (expanderWidths m a b v')) =>
                    softBundleEmptyCount chv = (u v').val)).card : ℝ))) *
                ((softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) w
                    (u w).val -
                  softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) w) *
                (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                    (u v).val -
                  softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v))
             else 0) := by
          have h := softWp_sum_kappa (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) X
            (fun u => (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) w
                (u w).val -
              softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) w) *
              (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                (u v).val -
              softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v))
          refine Eq.trans ?_ h
          apply Finset.sum_congr rfl
          intro ch _
          show softWp (E:=E) X ch *
              ((softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                  (softEmptyCounts ch v) -
                softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v) *
              (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) w
                  (softEmptyCounts ch w) -
                softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) w)) =
            softWp (E:=E) X ch *
              ((softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) w
                  (softEmptyCounts ch w) -
                softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) w) *
              (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                  (softEmptyCounts ch v) -
                softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v))
          ring
        have hFK : (∑ u : ∀ v', Fin (expanderBundleNumbers q r v' + 1),
              (if ∀ v', 0 < (u v').val ↔ v' ∈ X then
                (1/2:ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) *
                  (∏ v', (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v'),
                    Finset (Fin (expanderWidths m a b v')) =>
                      softBundleEmptyCount chv = (u v').val)).card : ℝ))) *
                  ((softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) w
                      (u w).val -
                    softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) w) *
                  (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                      (u v).val -
                    softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v))
               else 0)) =
            ∑ u : ∀ v', Fin (expanderBundleNumbers q r v' + 1),
              (if ∀ v', 0 < (u v').val ↔ v' ∈ X then
                (1/2:ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) *
                  (∏ v', (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v'),
                    Finset (Fin (expanderWidths m a b v')) =>
                      softBundleEmptyCount chv = (u v').val)).card : ℝ))) *
                  (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) w
                      (u w).val -
                    softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) w) *
                  (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                      ((fun v' : {v' // v' ≠ w} => u v'.1) ⟨v, hvw⟩).val -
                    softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v)
               else 0) := by
          apply Finset.sum_congr rfl
          intro u _
          by_cases hpat : ∀ v', 0 < (u v').val ↔ v' ∈ X <;> simp [hpat] <;> ring
        refine (h1.trans (hFK.trans (softκ_factor_isolated (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) hwI
            (f := fun k => softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r)
              (defectsInStatus (softBlockEdges E) X) w k -
              softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) w)
            (g := fun y => softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r)
              (defectsInStatus (softBlockEdges E) X) v (y ⟨v, hvw⟩).val -
              softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v)))).trans ?_
        simp only [softBadFiber_center_sub_sum_eq_zero hw hwI, mul_zero]
      · apply Finset.sum_eq_zero
        intro ch _
        have h0 := softWp_center_sub_eq_zero hw hvI ch
        calc softWp (E:=E) X ch *
              ((softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                  (softEmptyCounts ch v) -
                softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v) *
              (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) w
                  (softEmptyCounts ch w) -
                softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) w))
            = (softWp (E:=E) X ch *
              (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                  (softEmptyCounts ch v) -
                softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v)) *
              (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) w
                  (softEmptyCounts ch w) -
                softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) w) := by ring
          _ = 0 := by rw [h0, zero_mul]
  have hdiag : ∀ v : Fin m ⊕ Fin m,
      (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
        softWp (E:=E) X ch *
          ((softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
              (softEmptyCounts ch v) -
            softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v) *
          (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
              (softEmptyCounts ch v) -
            softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v))) ≤
      (if v ∈ isolatedBadBlocks (softBlockEdges E) X then
        W * (711^2 * ((expanderWidths m a b v : ℝ))^2) else 0) := by
    intro v
    by_cases hvI : v ∈ isolatedBadBlocks (softBlockEdges E) X
    · rw [ite_eq_left hvI]
      have h1 : (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
            softWp (E:=E) X ch *
              ((softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                  (softEmptyCounts ch v) -
                softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v) *
              (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                  (softEmptyCounts ch v) -
                softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v))) =
          ∑ u : ∀ v', Fin (expanderBundleNumbers q r v' + 1),
            (if ∀ v', 0 < (u v').val ↔ v' ∈ X then
              (1/2:ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) *
                (∏ v', (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v'),
                  Finset (Fin (expanderWidths m a b v')) =>
                    softBundleEmptyCount chv = (u v').val)).card : ℝ))) *
                ((softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                    (u v).val -
                  softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v)^2)
             else 0) := by
        have h := softWp_sum_kappa (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) X
          (fun u => (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
              (u v).val -
            softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v)^2)
        refine Eq.trans ?_ h
        apply Finset.sum_congr rfl
        intro ch _
        show softWp (E:=E) X ch *
            ((softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                (softEmptyCounts ch v) -
              softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v) *
            (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                (softEmptyCounts ch v) -
              softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v)) =
          softWp (E:=E) X ch *
            (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                (softEmptyCounts ch v) -
              softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v)^2
        rw [pow_two]
      have hFK : (∑ u : ∀ v', Fin (expanderBundleNumbers q r v' + 1),
            (if ∀ v', 0 < (u v').val ↔ v' ∈ X then
              (1/2:ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) *
                (∏ v', (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v'),
                  Finset (Fin (expanderWidths m a b v')) =>
                    softBundleEmptyCount chv = (u v').val)).card : ℝ))) *
                ((softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                    (u v).val -
                  softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v)^2) *
                (1:ℝ)
             else 0)) =
          ∑ u : ∀ v', Fin (expanderBundleNumbers q r v' + 1),
            (if ∀ v', 0 < (u v').val ↔ v' ∈ X then
              (1/2:ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) *
                (∏ v', (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v'),
                  Finset (Fin (expanderWidths m a b v')) =>
                    softBundleEmptyCount chv = (u v').val)).card : ℝ))) *
                ((softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                    (u v).val -
                  softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v)^2)
             else 0) := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases hpat : ∀ v', 0 < (u v').val ↔ v' ∈ X <;> simp [hpat]
      have hfact := softκ_factor_isolated (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) hvI
        (f := fun k => (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r)
          (defectsInStatus (softBlockEdges E) X) v k -
          softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v)^2)
        (g := fun _ => (1:ℝ))
      have hRest : 0 ≤ ∑ rest : ∀ w : {w // w ≠ v}, Fin (expanderBundleNumbers q r w.1 + 1),
          (if ∀ w : {w // w ≠ v}, 0 < (rest w).val ↔ w.1 ∈ X then
            softRestWeight (a:=a) (b:=b) (E:=E) v rest * (1:ℝ) else 0) := by
        apply Finset.sum_nonneg
        intro rest _
        by_cases hpat : ∀ w : {w // w ≠ v}, 0 < (rest w).val ↔ w.1 ∈ X
        · rw [ite_eq_left hpat]
          apply mul_nonneg _ (by norm_num)
          unfold softRestWeight
          apply mul_nonneg
          · exact Real.rpow_nonneg (by norm_num) _
          · exact Finset.prod_nonneg (fun w _ => Nat.cast_nonneg _)
        · rw [ite_eq_right hpat]
      have hS2 : (∑ k : Fin (expanderBundleNumbers q r v + 1),
          (if 0 < k.val ↔ v ∈ X then
            (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
              Finset (Fin (expanderWidths m a b v)) =>
                softBundleEmptyCount chv = k.val)).card : ℝ)) *
              ((softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v k.val -
                softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v)^2)
            else 0)) ≤
        ((badBlockSelections (expanderBundleNumbers q r v)
          (expanderWidths m a b v)).card : ℝ) * (711^2 * ((expanderWidths m a b v : ℝ))^2) :=
        softBadFiber_center_sq_fin_le hw hnb hvI
      have hW_eq : W = (∑ rest : ∀ w : {w // w ≠ v}, Fin (expanderBundleNumbers q r w.1 + 1),
            (if ∀ w : {w // w ≠ v}, 0 < (rest w).val ↔ w.1 ∈ X then
              softRestWeight (a:=a) (b:=b) (E:=E) v rest * (1:ℝ) else 0)) *
          ((badBlockSelections (expanderBundleNumbers q r v)
            (expanderWidths m a b v)).card : ℝ) := by
        have hvX : v ∈ X := (Finset.mem_sdiff.mp hvI).1
        have hpatk : ∀ k : Fin (expanderBundleNumbers q r v + 1),
            (0 < k.val ↔ v ∈ X) ↔ 0 < k.val := fun k => by simp [hvX]
        have hk0 : (∑ k : Fin (expanderBundleNumbers q r v + 1),
            (if 0 < k.val ↔ v ∈ X then
              (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
                Finset (Fin (expanderWidths m a b v)) =>
                  softBundleEmptyCount chv = k.val)).card : ℝ)) * (1:ℝ) else 0)) =
            ((badBlockSelections (expanderBundleNumbers q r v)
              (expanderWidths m a b v)).card : ℝ) := by
          have hcong : ∀ k : Fin (expanderBundleNumbers q r v + 1),
              (if 0 < k.val ↔ v ∈ X then
                (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
                  Finset (Fin (expanderWidths m a b v)) =>
                    softBundleEmptyCount chv = k.val)).card : ℝ)) * (1:ℝ) else 0) =
                (if 0 < k.val then
                  (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
                    Finset (Fin (expanderWidths m a b v)) =>
                      softBundleEmptyCount chv = k.val)).card : ℝ)) * (1:ℝ) else 0) := by
            intro k
            by_cases hk0 : 0 < k.val
            · rw [ite_eq_left ((hpatk k).mpr hk0), ite_eq_left hk0]
            · rw [ite_eq_right (fun h => hk0 ((hpatk k).mp h)), ite_eq_right hk0]
          rw [Finset.sum_congr rfl (fun k _ => hcong k),
            sum_fin_eq_sum_range_ite
              (G := fun k => (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
                Finset (Fin (expanderWidths m a b v)) =>
                  softBundleEmptyCount chv = k)).card : ℝ)) * (1:ℝ))
              (P := fun k => 0 < k)]
          have hterm : ∀ k ∈ range (expanderBundleNumbers q r v + 1),
              (if 0 < k then (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
                Finset (Fin (expanderWidths m a b v)) =>
                  softBundleEmptyCount chv = k)).card : ℝ)) * (1:ℝ) else 0) =
                (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
                  Finset (Fin (expanderWidths m a b v)) =>
                    softBundleEmptyCount chv = k)).card : ℝ)) * (if 0 < k then (1:ℝ) else 0) := by
            intro k _
            by_cases hk : 0 < k <;> simp [hk]
          rw [Finset.sum_congr rfl hterm]
          exact softBadFiber_card_eq
        have htot : W = ∑ u : ∀ v', Fin (expanderBundleNumbers q r v' + 1),
            (if ∀ v', 0 < (u v').val ↔ v' ∈ X then
              (1/2:ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) *
                (∏ v', (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v'),
                  Finset (Fin (expanderWidths m a b v')) =>
                    softBundleEmptyCount chv = (u v').val)).card : ℝ))) * (1:ℝ) * (1:ℝ)
             else 0) := by
          calc W = ∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
                softWp (E:=E) X ch := hW
            _ = ∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
                softWp (E:=E) X ch * (fun _ => (1:ℝ))
                  (fun v' => (⟨softEmptyCounts ch v',
                    Nat.lt_succ_of_le (softEmptyCounts_le ch v')⟩ :
                    Fin (expanderBundleNumbers q r v' + 1))) := by
                apply Finset.sum_congr rfl
                intro ch _
                simp
            _ = ∑ u : ∀ v', Fin (expanderBundleNumbers q r v' + 1),
                (if ∀ v', 0 < (u v').val ↔ v' ∈ X then
                  (1/2:ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) *
                    (∏ v', (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v'),
                      Finset (Fin (expanderWidths m a b v')) =>
                        softBundleEmptyCount chv = (u v').val)).card : ℝ))) * (fun _ => (1:ℝ)) u
                 else 0) :=
                softWp_sum_kappa (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) X (fun _ => (1:ℝ))
            _ = ∑ u : ∀ v', Fin (expanderBundleNumbers q r v' + 1),
                (if ∀ v', 0 < (u v').val ↔ v' ∈ X then
                  (1/2:ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) *
                    (∏ v', (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v'),
                      Finset (Fin (expanderWidths m a b v')) =>
                        softBundleEmptyCount chv = (u v').val)).card : ℝ))) * (1:ℝ) * (1:ℝ)
                 else 0) := by
                apply Finset.sum_congr rfl
                intro u _
                by_cases hp : ∀ v', 0 < (u v').val ↔ v' ∈ X <;> simp [hp]
        rw [htot, ← hk0]
        exact softκ_factor_isolated (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) hvI
          (f := fun _ => (1:ℝ)) (g := fun _ => (1:ℝ))
      calc (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
            softWp (E:=E) X ch *
              ((softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                  (softEmptyCounts ch v) -
                softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v) *
              (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                  (softEmptyCounts ch v) -
                softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v)))
          = (∑ rest : ∀ w : {w // w ≠ v}, Fin (expanderBundleNumbers q r w.1 + 1),
              (if ∀ w : {w // w ≠ v}, 0 < (rest w).val ↔ w.1 ∈ X then
                softRestWeight (a:=a) (b:=b) (E:=E) v rest * (1:ℝ) else 0)) *
            (∑ k : Fin (expanderBundleNumbers q r v + 1),
              (if 0 < k.val ↔ v ∈ X then
                (((univ.filter (fun chv : ∀ j : Fin (expanderBundleNumbers q r v),
                  Finset (Fin (expanderWidths m a b v)) =>
                    softBundleEmptyCount chv = k.val)).card : ℝ)) *
                  ((softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v k.val -
                    softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v)^2)
                else 0)) := h1.trans (hFK.symm.trans hfact)
        _ ≤ (∑ rest : ∀ w : {w // w ≠ v}, Fin (expanderBundleNumbers q r w.1 + 1),
              (if ∀ w : {w // w ≠ v}, 0 < (rest w).val ↔ w.1 ∈ X then
                softRestWeight (a:=a) (b:=b) (E:=E) v rest * (1:ℝ) else 0)) *
            (((badBlockSelections (expanderBundleNumbers q r v)
              (expanderWidths m a b v)).card : ℝ) * (711^2 * ((expanderWidths m a b v : ℝ))^2)) :=
            mul_le_mul_of_nonneg_left hS2 hRest
        _ = W * (711^2 * ((expanderWidths m a b v : ℝ))^2) := by
            rw [hW_eq]
            ring
    · rw [ite_eq_right hvI]
      have h0sum : (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
          softWp (E:=E) X ch *
            ((softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                (softEmptyCounts ch v) -
              softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v) *
            (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                (softEmptyCounts ch v) -
              softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v))) = 0 := by
        apply Finset.sum_eq_zero
        intro ch _
        have h0 := softWp_center_sub_eq_zero hw hvI ch
        calc softWp (E:=E) X ch *
              ((softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                  (softEmptyCounts ch v) -
                softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v) *
              (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                  (softEmptyCounts ch v) -
                softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v))
            = (softWp (E:=E) X ch *
              (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                  (softEmptyCounts ch v) -
                softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v)) *
              (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                  (softEmptyCounts ch v) -
                softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v) := by ring
          _ = 0 := by rw [h0, zero_mul]
      rw [h0sum]
  rw [hstep]
  have hsingle : ∀ v : Fin m ⊕ Fin m,
      (∑ w, ∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
        softWp (E:=E) X ch *
          ((softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
              (softEmptyCounts ch v) -
            softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v) *
          (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) w
              (softEmptyCounts ch w) -
            softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) w))) =
        ∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
          softWp (E:=E) X ch *
            ((softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                (softEmptyCounts ch v) -
              softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v) *
            (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
                (softEmptyCounts ch v) -
              softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v)) := by
    intro v
    exact Finset.sum_eq_single v (fun w _ hwv => hcross v w hwv.symm)
      (fun hmem => absurd (Finset.mem_univ v) hmem)
  rw [Finset.sum_congr rfl (fun v _ => hsingle v)]
  calc (∑ v, ∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
        softWp (E:=E) X ch *
          ((softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
              (softEmptyCounts ch v) -
            softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v) *
          (softBlockCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) v
              (softEmptyCounts ch v) -
            softμ' (a:=a) (b:=b) (q:=q) (r:=r) (isolatedBadBlocks (softBlockEdges E) X) v)))
      ≤ ∑ v, (if v ∈ isolatedBadBlocks (softBlockEdges E) X then
          W * (711^2 * ((expanderWidths m a b v : ℝ))^2) else 0) :=
        Finset.sum_le_sum (fun v _ => hdiag v)
    _ = ∑ v ∈ isolatedBadBlocks (softBlockEdges E) X, W * (711^2 * ((expanderWidths m a b v : ℝ))^2) := by
        rw [← Finset.sum_filter]
        congr 1
        ext x
        simp
    _ = W * (711^2 * ∑ v ∈ isolatedBadBlocks (softBlockEdges E) X,
          ((expanderWidths m a b v : ℝ))^2) := by
        rw [Finset.mul_sum, Finset.mul_sum]

theorem sum_sub_countMean_eq_zero' {Ω : Type*} (s : Finset Ω) (f : Ω → ℝ) :
    (∑ x ∈ s, (f x - countMean s f)) = 0 := by
  classical
  by_cases hs : s.card = 0
  · rw [Finset.card_eq_zero.mp hs]
    simp
  · have hne : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs
    have hmul : (s.card : ℝ) * ((∑ x ∈ s, f x) / (s.card : ℝ)) = ∑ x ∈ s, f x := by
      rw [mul_comm ((s.card : ℝ)) ((∑ x ∈ s, f x) / (s.card : ℝ)), div_mul_cancel₀ _ hne]
    unfold countMean
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hmul, sub_self]

theorem sum_card_sub_half_eq_zero {V : Type*} [Fintype V] [DecidableEq V] :
    (∑ T : Finset V, ((T.card : ℝ) - (Fintype.card V : ℝ) / 2)) = 0 := by
  classical
  have h2 := countMean_univ_subsets (V := V)
  unfold countMean at h2
  rw [Finset.card_univ] at h2
  have hpos : (Fintype.card (Finset V) : ℝ) ≠ 0 := by
    rw [Fintype.card_finset]
    positivity
  have hsum : (∑ T : Finset V, (T.card : ℝ)) =
      (Fintype.card (Finset V) : ℝ) * ((Fintype.card V : ℝ) / 2) :=
    ((div_eq_iff hpos).mp h2).trans (mul_comm _ _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hsum, sub_self]

theorem softMF_diag_move_cross_eq_zero (hw : ∀ v, 0 < expanderWidths m a b v)
    (X : Finset (Fin m ⊕ Fin m)) :
    (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
      softWp (E:=E) X ch * ((softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch -
        softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch) *
        (softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch -
        expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X)))) = 0 := by
  classical
  rw [softWp_fiber_sum X (Φ := fun ch => (softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch -
        softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch) *
        (softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch -
        expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X)))]
  apply Finset.sum_eq_zero
  intro u _
  by_cases hpat : ∀ v, 0 < (u v).val ↔ v ∈ X
  · rw [ite_eq_left hpat]
    have hconst : ∀ ch ∈ univ.filter (fun ch : BlockBundlePick (expanderBundleNumbers q r)
          (expanderWidths m a b) => ∀ v, softEmptyCounts ch v = (u v).val),
        softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch =
        softCodeCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) u := by
      intro ch hch
      have hch2 : ∀ v, softEmptyCounts ch v = (u v).val := (Finset.mem_filter.mp hch).2
      unfold softChCenter softCodeCenter
      apply Finset.sum_congr rfl
      intro v _
      rw [hch2 v]
    have hsum0 : (∑ ch ∈ univ.filter (fun ch : BlockBundlePick (expanderBundleNumbers q r)
          (expanderWidths m a b) => ∀ v, softEmptyCounts ch v = (u v).val),
        (softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch -
        softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch)) = 0 := by
      rw [Finset.sum_sub_distrib,
        softMF_fiber_sum hw (defectsInStatus (softBlockEdges E) X) u]
      have hcc : (∑ ch ∈ univ.filter (fun ch : BlockBundlePick (expanderBundleNumbers q r)
            (expanderWidths m a b) => ∀ v, softEmptyCounts ch v = (u v).val),
          softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch) =
          (((univ.filter (fun ch : BlockBundlePick (expanderBundleNumbers q r)
            (expanderWidths m a b) => ∀ v, softEmptyCounts ch v = (u v).val)).card : ℝ)) *
          softCodeCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) u := by
        rw [Finset.sum_congr rfl (fun ch hch => hconst ch hch), Finset.sum_const, nsmul_eq_mul]
      rw [hcc, sub_self]
    have hfact : (∑ ch ∈ univ.filter (fun ch : BlockBundlePick (expanderBundleNumbers q r)
          (expanderWidths m a b) => ∀ v, softEmptyCounts ch v = (u v).val),
        (softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch -
        softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch) *
        (softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch -
        expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X))) =
        (softCodeCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) u -
        expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X)) *
        (∑ ch ∈ univ.filter (fun ch : BlockBundlePick (expanderBundleNumbers q r)
          (expanderWidths m a b) => ∀ v, softEmptyCounts ch v = (u v).val),
        (softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch -
        softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ch hch
      rw [hconst ch hch]
      ring
    rw [hfact, hsum0, mul_zero, mul_zero]
  · rw [ite_eq_right hpat]

theorem softY_secondMoment_le (hw : ∀ v, 0 < expanderWidths m a b v)
    (hnb : ∀ v, expanderBundleNumbers q r v ≤ 710 * 2^(expanderWidths m a b v))
    {Xtra : Type*} [Fintype Xtra] [DecidableEq Xtra]
    (X : Finset (Fin m ⊕ Fin m)) (goodExtra : Finset (Finset Xtra)) :
    (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
      (softYSize (defectsInStatus (softBlockEdges E) X) x -
        softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X)^2) ≤
    (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x) *
      (2 * (∑ v, (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2)) +
        711^2 * (∑ v ∈ isolatedBadBlocks (softBlockEdges E) X, ((expanderWidths m a b v : ℝ))^2) +
        (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 4 +
        countSecondMoment goodExtra (fun e : Finset Xtra => (e.card : ℝ))
          (countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ)))) := by
  classical
  have hWtot : (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x) =
      (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
        softWp (E:=E) X ch) *
      (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) *
      (Fintype.card (SoftFill m a b q r) : ℝ) * (goodExtra.card : ℝ) := by
    rw [softWeightX_sum (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) X goodExtra]
    unfold softWp
    ring
  have hdecomp : ∀ x : SoftCoupled m a b q r E Xtra,
      softYSize (defectsInStatus (softBlockEdges E) X) x -
        softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X =
      ((softVarSizeℕ (softFilled (defectsInStatus (softBlockEdges E) X) x.1 x.2.2.1) : ℝ) -
        softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1) +
      (softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1 -
        softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1) +
      (softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1 -
        expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X)) +
      ((x.2.1.card : ℝ) - (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 2) +
      ((x.2.2.2.card : ℝ) - countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ))) := by
    intro x
    unfold softYSize softYMean
    ring
  have hfillg : ∀ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
      (∑ g : SoftFill m a b q r,
        (((softVarSizeℕ (softFilled (defectsInStatus (softBlockEdges E) X) ch g) : ℝ) -
          softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch))^2) ≤
      (Fintype.card (SoftFill m a b q r) : ℝ) *
        (∑ v, (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2)) := by
    intro ch
    have h2 := softFill_secondMoment_le hw (defectsInStatus (softBlockEdges E) X) ch
    unfold countSecondMoment countMean at h2
    rw [Finset.card_univ] at h2
    by_cases hcard : Fintype.card (SoftFill m a b q r) = 0
    · have huniv : (Finset.univ : Finset (SoftFill m a b q r)) = ∅ := by
        rw [← Finset.card_eq_zero, Finset.card_univ]
        exact hcard
      rw [huniv, Finset.sum_empty]
      simp [hcard]
    · have hpos : (0:ℝ) < (Fintype.card (SoftFill m a b q r) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hcard
      have hle := (div_le_iff₀ hpos).mp h2
      have hle2 : (∑ g : SoftFill m a b q r,
          (((softVarSizeℕ (softFilled (defectsInStatus (softBlockEdges E) X) ch g) : ℝ) -
            softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch))^2) ≤
          (∑ v, (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2)) *
            (Fintype.card (SoftFill m a b q r) : ℝ) := hle
      linarith [hle2]
  have hfill2 : (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
        (((softVarSizeℕ (softFilled (defectsInStatus (softBlockEdges E) X) x.1 x.2.2.1) : ℝ) -
          softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1))^2) ≤
      (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x) *
        (∑ v, (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2)) := by
    calc (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
          (((softVarSizeℕ (softFilled (defectsInStatus (softBlockEdges E) X) x.1 x.2.2.1) : ℝ) -
            softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1))^2)
        = (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) * (goodExtra.card : ℝ) *
          (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
            softWp (E:=E) X ch * (∑ g : SoftFill m a b q r,
              (((softVarSizeℕ (softFilled (defectsInStatus (softBlockEdges E) X) ch g) : ℝ) -
                softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch))^2)) :=
          softWeightX_sum_chg_one (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) X goodExtra
            (fun ch g => (((softVarSizeℕ (softFilled (defectsInStatus (softBlockEdges E) X) ch g) : ℝ) -
              softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch))^2)
      _ ≤ (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) * (goodExtra.card : ℝ) *
          (((Fintype.card (SoftFill m a b q r) : ℝ) *
            (∑ v, (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2))) *
            (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
              softWp (E:=E) X ch)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
                softWp (E:=E) X ch * (∑ g : SoftFill m a b q r,
                  (((softVarSizeℕ (softFilled (defectsInStatus (softBlockEdges E) X) ch g) : ℝ) -
                    softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch))^2))
              ≤ ∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
                softWp (E:=E) X ch * ((Fintype.card (SoftFill m a b q r) : ℝ) *
                  (∑ v, (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2))) :=
                Finset.sum_le_sum (fun ch _ =>
                  mul_le_mul_of_nonneg_left (hfillg ch) (softWp_nonneg X ch))
            _ = ((Fintype.card (SoftFill m a b q r) : ℝ) *
                  (∑ v, (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2))) *
                (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
                  softWp (E:=E) X ch) := by
                rw [Finset.sum_congr rfl (fun ch _ => mul_comm _ _), ← Finset.mul_sum]
      _ = (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x) *
          (∑ v, (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2)) := by
          rw [hWtot]
          ring
  have hsums1 : (∑ Gc : Finset (ExpanderClauses E q r 48), (1:ℝ)) =
      (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
  have hsums2 : (∑ g : SoftFill m a b q r, (1:ℝ)) =
      (Fintype.card (SoftFill m a b q r) : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hsums3 : (∑ e : Finset Xtra, (if e ∈ goodExtra then (1:ℝ) else 0)) =
      (goodExtra.card : ℝ) := by
    rw [← Finset.sum_filter]
    have hfil : Finset.univ.filter (fun e => e ∈ goodExtra) = goodExtra := by
      ext e
      simp
    rw [hfil, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hdiag2 : (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
        (softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1 -
          softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1)^2) ≤
      (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x) *
        (∑ v, (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2)) := by
    calc (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
          (softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1 -
            softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1)^2)
        = (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
            softWp (E:=E) X ch * (softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch -
              softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch)^2) *
          (∑ Gc : Finset (ExpanderClauses E q r 48), (1:ℝ)) *
          (∑ g : SoftFill m a b q r, (1:ℝ)) *
          (∑ e : Finset Xtra, (if e ∈ goodExtra then (1:ℝ) else 0)) := by
          refine Eq.trans ?_ (softWeightX_sum_split' (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) X goodExtra
            (fun ch => (softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch -
              softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch)^2)
            (fun _ => (1:ℝ)) (fun _ => (1:ℝ)) (fun _ => (1:ℝ)))
          apply Finset.sum_congr rfl
          intro x _
          ring
      _ ≤ (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x) *
          (∑ v, (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2)) := by
          rw [hsums1, hsums2, hsums3, hWtot]
          have hle := softMF_diag_le (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) hw (defectsInStatus (softBlockEdges E) X) X
          calc (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
                softWp (E:=E) X ch * (softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch -
                  softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch)^2) *
              (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) *
              (Fintype.card (SoftFill m a b q r) : ℝ) * (goodExtra.card : ℝ)
              ≤ (((∑ v, (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2)) *
                  (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
                    softWp (E:=E) X ch)) *
                  (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48))) *
                (Fintype.card (SoftFill m a b q r) : ℝ) * (goodExtra.card : ℝ) := by
                apply mul_le_mul_of_nonneg_right
                · apply mul_le_mul_of_nonneg_right
                  · apply mul_le_mul_of_nonneg_right hle (by positivity)
                  · positivity
                · positivity
            _ = ((∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
                  softWp (E:=E) X ch) *
                (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) *
                (Fintype.card (SoftFill m a b q r) : ℝ) * (goodExtra.card : ℝ)) *
                (∑ v, (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2)) := by
                ring
  have hmove2 : (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
        (softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1 -
          expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X))^2) ≤
      (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x) *
        (711^2 * (∑ v ∈ isolatedBadBlocks (softBlockEdges E) X, ((expanderWidths m a b v : ℝ))^2)) := by
    calc (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
          (softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1 -
            expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X))^2)
        = (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
            softWp (E:=E) X ch *
              (softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch -
                expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X))^2) *
          (∑ Gc : Finset (ExpanderClauses E q r 48), (1:ℝ)) *
          (∑ g : SoftFill m a b q r, (1:ℝ)) *
          (∑ e : Finset Xtra, (if e ∈ goodExtra then (1:ℝ) else 0)) := by
          refine Eq.trans ?_ (softWeightX_sum_split' (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) X goodExtra
            (fun ch => (softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch -
              expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X))^2)
            (fun _ => (1:ℝ)) (fun _ => (1:ℝ)) (fun _ => (1:ℝ)))
          apply Finset.sum_congr rfl
          intro x _
          ring
      _ ≤ (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x) *
          (711^2 * (∑ v ∈ isolatedBadBlocks (softBlockEdges E) X, ((expanderWidths m a b v : ℝ))^2)) := by
          rw [hsums1, hsums2, hsums3, hWtot]
          have hle := softChCenter_movement_le (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) hw hnb X
          calc (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
                softWp (E:=E) X ch *
                  (softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch -
                    expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X))^2) *
              (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) *
              (Fintype.card (SoftFill m a b q r) : ℝ) * (goodExtra.card : ℝ)
              ≤ (((∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
                    softWp (E:=E) X ch) *
                  (711^2 * (∑ v ∈ isolatedBadBlocks (softBlockEdges E) X,
                    ((expanderWidths m a b v : ℝ))^2))) *
                  (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48))) *
                (Fintype.card (SoftFill m a b q r) : ℝ) * (goodExtra.card : ℝ) := by
                apply mul_le_mul_of_nonneg_right
                · apply mul_le_mul_of_nonneg_right
                  · apply mul_le_mul_of_nonneg_right hle (by positivity)
                  · positivity
                · positivity
            _ = ((∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
                  softWp (E:=E) X ch) *
                (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) *
                (Fintype.card (SoftFill m a b q r) : ℝ) * (goodExtra.card : ℝ)) *
                (711^2 * (∑ v ∈ isolatedBadBlocks (softBlockEdges E) X,
                  ((expanderWidths m a b v : ℝ))^2)) := by
                ring
  have hclausesq : (∑ Gc : Finset (ExpanderClauses E q r 48),
        (((Gc.card : ℝ) - (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 2))^2) =
      (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) *
        ((Fintype.card (ExpanderClauses E q r 48) : ℝ) / 4) := by
    have h2 := countVariance_univ_subsets (V := ExpanderClauses E q r 48)
    rw [countMean_univ_subsets] at h2
    unfold countSecondMoment countMean at h2
    rw [Finset.card_univ, Fintype.card_finset] at h2
    have hpos : (((2^(Fintype.card (ExpanderClauses E q r 48)) : ℕ) : ℝ)) ≠ 0 := by positivity
    have h3 := (div_eq_iff hpos).mp h2
    exact h3.trans (by push_cast; ring)
  have hclause2 : (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
        (((x.2.1.card : ℝ) - (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 2))^2) =
      (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x) *
        ((Fintype.card (ExpanderClauses E q r 48) : ℝ) / 4) := by
    calc (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
          (((x.2.1.card : ℝ) - (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 2))^2)
        = (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
            softWp (E:=E) X ch * (1:ℝ)) *
          (∑ Gc : Finset (ExpanderClauses E q r 48),
            (((Gc.card : ℝ) - (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 2))^2) *
          (∑ g : SoftFill m a b q r, (1:ℝ)) *
          (∑ e : Finset Xtra, (if e ∈ goodExtra then (1:ℝ) else 0)) := by
          refine Eq.trans ?_ (softWeightX_sum_split' (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) X goodExtra
            (fun _ => (1:ℝ))
            (fun Gc => (((Gc.card : ℝ) - (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 2))^2)
            (fun _ => (1:ℝ)) (fun _ => (1:ℝ)))
          apply Finset.sum_congr rfl
          intro x _
          ring
      _ = (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x) *
          ((Fintype.card (ExpanderClauses E q r 48) : ℝ) / 4) := by
          rw [hclausesq, hsums2, hsums3, hWtot]
          simp only [mul_one]
          ring
  have hextra2 : (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
        (((x.2.2.2.card : ℝ) - countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ))))^2) =
      (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x) *
        countSecondMoment goodExtra (fun e : Finset Xtra => (e.card : ℝ))
          (countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ))) := by
    have hsum_eq : (∑ e : Finset Xtra,
          (if e ∈ goodExtra then ((e.card : ℝ) -
            countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ)))^2 else 0)) =
        (goodExtra.card : ℝ) *
          countSecondMoment goodExtra (fun e : Finset Xtra => (e.card : ℝ))
            (countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ))) := by
      rw [← Finset.sum_filter]
      have hfil : Finset.univ.filter (fun e => e ∈ goodExtra) = goodExtra := by
        ext e
        simp
      rw [hfil]
      unfold countSecondMoment countMean
      by_cases hcard : goodExtra.card = 0
      · rw [Finset.card_eq_zero.mp hcard]
        simp
      · have hne : (goodExtra.card : ℝ) ≠ 0 := by exact_mod_cast hcard
        rw [mul_div_assoc', mul_div_cancel_left₀ _ hne]
    calc (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
          (((x.2.2.2.card : ℝ) - countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ))))^2)
        = (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
            softWp (E:=E) X ch * (1:ℝ)) *
          (∑ Gc : Finset (ExpanderClauses E q r 48), (1:ℝ)) *
          (∑ g : SoftFill m a b q r, (1:ℝ)) *
          (∑ e : Finset Xtra, (if e ∈ goodExtra then
            (((e.card : ℝ) - countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ))))^2 else 0)) := by
          refine Eq.trans ?_ (softWeightX_sum_split' (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) X goodExtra
            (fun _ => (1:ℝ)) (fun _ => (1:ℝ)) (fun _ => (1:ℝ))
            (fun e => (((e.card : ℝ) -
              countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ))))^2))
          apply Finset.sum_congr rfl
          intro x _
          ring
      _ = (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x) *
          countSecondMoment goodExtra (fun e : Finset Xtra => (e.card : ℝ))
            (countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ))) := by
          rw [hsums1, hsums2, hsum_eq, hWtot]
          simp only [mul_one]
          ring
  have hclause0 : (∑ Gc : Finset (ExpanderClauses E q r 48),
        ((Gc.card : ℝ) - (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 2)) = 0 :=
    sum_card_sub_half_eq_zero
  have hextra0 : (∑ e : Finset Xtra,
        (if e ∈ goodExtra then ((e.card : ℝ) -
          countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ))) else 0)) = 0 := by
    rw [← Finset.sum_filter]
    have hfil : Finset.univ.filter (fun e => e ∈ goodExtra) = goodExtra := by
      ext e
      simp
    rw [hfil]
    exact sum_sub_countMean_eq_zero' goodExtra _
  have hcfill : ∀ Ψ : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b) →
        Finset (ExpanderClauses E q r 48) → Finset Xtra → ℝ,
      (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
        (((softVarSizeℕ (softFilled (defectsInStatus (softBlockEdges E) X) x.1 x.2.2.1) : ℝ) -
          softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1) *
          Ψ x.1 x.2.1 x.2.2.2)) = 0 := by
    intro Ψ
    calc (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
          (((softVarSizeℕ (softFilled (defectsInStatus (softBlockEdges E) X) x.1 x.2.2.1) : ℝ) -
            softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1) *
            Ψ x.1 x.2.1 x.2.2.2))
        = ∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
          ((softVarSizeℕ (softFilled (defectsInStatus (softBlockEdges E) X) x.1 x.2.2.1) : ℝ) -
            softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1) *
          Ψ x.1 x.2.1 x.2.2.2 := by
          apply Finset.sum_congr rfl
          intro x _
          ring
      _ = ∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
          ((1/2:ℝ)^((softForcedSet E ch).card) * (if softStatusOf ch = X then 1 else 0)) *
            (∑ g : SoftFill m a b q r,
              ((softVarSizeℕ (softFilled (defectsInStatus (softBlockEdges E) X) ch g) : ℝ) -
                softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch)) *
            (∑ Gc : Finset (ExpanderClauses E q r 48), ∑ e : Finset Xtra,
              (if e ∈ goodExtra then (1:ℝ) else 0) * Ψ ch Gc e) :=
          softWeightX_sum_chg (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) X goodExtra
            (fun ch g => ((softVarSizeℕ (softFilled (defectsInStatus (softBlockEdges E) X) ch g) : ℝ) -
              softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch)) Ψ
      _ = 0 := by
          apply Finset.sum_eq_zero
          intro ch _
          have h0 : (∑ g : SoftFill m a b q r,
              ((softVarSizeℕ (softFilled (defectsInStatus (softBlockEdges E) X) ch g) : ℝ) -
                softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch)) = 0 :=
            softFilled_sub_mf_sum_g_eq_zero hw (defectsInStatus (softBlockEdges E) X) ch
          simp only [h0, mul_zero, zero_mul]
  have hcsplit : ∀ (A : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b) → ℝ)
      (C : Finset (ExpanderClauses E q r 48) → ℝ) (D : SoftFill m a b q r → ℝ)
      (Bf : Finset Xtra → ℝ),
      (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
          softWp (E:=E) X ch * A ch) * (∑ Gc : Finset (ExpanderClauses E q r 48), C Gc) *
        (∑ g : SoftFill m a b q r, D g) *
        (∑ e : Finset Xtra, (if e ∈ goodExtra then Bf e else 0)) = 0 →
      (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
        (A x.1 * C x.2.1 * D x.2.2.1 * Bf x.2.2.2)) = 0 := by
    intro A C D Bf h0
    exact (softWeightX_sum_split' (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) X goodExtra A C D Bf).trans h0
  have hc_f_diag : (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
        (((softVarSizeℕ (softFilled (defectsInStatus (softBlockEdges E) X) x.1 x.2.2.1) : ℝ) -
          softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1) *
        (softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1 -
          softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1))) = 0 := by
    refine Eq.trans ?_ (hcfill (fun ch _ _ =>
      softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch -
        softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch))
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hc_f_move : (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
        (((softVarSizeℕ (softFilled (defectsInStatus (softBlockEdges E) X) x.1 x.2.2.1) : ℝ) -
          softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1) *
        (softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1 -
          expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X)))) = 0 := by
    refine Eq.trans ?_ (hcfill (fun ch _ _ =>
      softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch -
        expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X)))
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hc_f_clause : (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
        (((softVarSizeℕ (softFilled (defectsInStatus (softBlockEdges E) X) x.1 x.2.2.1) : ℝ) -
          softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1) *
        ((x.2.1.card : ℝ) - (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 2))) = 0 := by
    refine Eq.trans ?_ (hcfill (fun _ Gc _ =>
      (Gc.card : ℝ) - (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 2))
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hc_f_extra : (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
        (((softVarSizeℕ (softFilled (defectsInStatus (softBlockEdges E) X) x.1 x.2.2.1) : ℝ) -
          softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1) *
        ((x.2.2.2.card : ℝ) - countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ))))) = 0 := by
    refine Eq.trans ?_ (hcfill (fun _ _ e =>
      (e.card : ℝ) - countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ))))
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hc_d_move : (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
        ((softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1 -
          softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1) *
        (softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1 -
          expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X)))) = 0 := by
    refine Eq.trans ?_ (hcsplit
      (fun ch => (softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch -
          softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch) *
        (softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch -
          expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X)))
      (fun _ => (1:ℝ)) (fun _ => (1:ℝ)) (fun _ => (1:ℝ))
      (by simp only [softMF_diag_move_cross_eq_zero hw X, zero_mul]))
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hc_d_clause : (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
        ((softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1 -
          softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1) *
        ((x.2.1.card : ℝ) - (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 2))) = 0 := by
    refine Eq.trans ?_ (hcsplit
      (fun ch => softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch -
          softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch)
      (fun Gc => (Gc.card : ℝ) - (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 2)
      (fun _ => (1:ℝ)) (fun _ => (1:ℝ))
      (by simp only [hclause0, mul_zero, zero_mul]))
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hc_d_extra : (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
        ((softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1 -
          softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1) *
        ((x.2.2.2.card : ℝ) - countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ))))) = 0 := by
    refine Eq.trans ?_ (hcsplit
      (fun ch => softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch -
          softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch)
      (fun _ => (1:ℝ)) (fun _ => (1:ℝ))
      (fun e => (e.card : ℝ) - countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ)))
      (by simp only [hextra0, mul_zero]))
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hc_m_clause : (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
        ((softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1 -
          expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X)) *
        ((x.2.1.card : ℝ) - (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 2))) = 0 := by
    refine Eq.trans ?_ (hcsplit
      (fun ch => softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch -
          expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X))
      (fun Gc => (Gc.card : ℝ) - (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 2)
      (fun _ => (1:ℝ)) (fun _ => (1:ℝ))
      (by simp only [hclause0, mul_zero, zero_mul]))
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hc_m_extra : (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
        ((softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1 -
          expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X)) *
        ((x.2.2.2.card : ℝ) - countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ))))) = 0 := by
    refine Eq.trans ?_ (hcsplit
      (fun ch => softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) ch -
          expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X))
      (fun _ => (1:ℝ)) (fun _ => (1:ℝ))
      (fun e => (e.card : ℝ) - countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ)))
      (by simp only [hextra0, mul_zero]))
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hc_c_extra : (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
        (((x.2.1.card : ℝ) - (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 2) *
        ((x.2.2.2.card : ℝ) - countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ))))) = 0 := by
    refine Eq.trans ?_ (hcsplit
      (fun _ => (1:ℝ))
      (fun Gc => (Gc.card : ℝ) - (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 2)
      (fun _ => (1:ℝ))
      (fun e => (e.card : ℝ) - countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ)))
      (by simp only [hclause0, mul_zero, zero_mul]))
    apply Finset.sum_congr rfl
    intro x _
    ring
  have htot : (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
        (softYSize (defectsInStatus (softBlockEdges E) X) x -
          softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X)^2) =
      (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
        (((softVarSizeℕ (softFilled (defectsInStatus (softBlockEdges E) X) x.1 x.2.2.1) : ℝ) -
          softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1)^2)) +
      (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
        (softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1 -
          softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1)^2) +
      (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
        (softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1 -
          expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X))^2) +
      (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
        (((x.2.1.card : ℝ) - (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 2))^2) +
      (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
        (((x.2.2.2.card : ℝ) - countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ))))^2) := by
    have hexp : ∀ x : SoftCoupled m a b q r E Xtra,
        softWeightX (E:=E) X goodExtra x *
          (softYSize (defectsInStatus (softBlockEdges E) X) x -
            softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X)^2 =
        softWeightX (E:=E) X goodExtra x *
            (((softVarSizeℕ (softFilled (defectsInStatus (softBlockEdges E) X) x.1 x.2.2.1) : ℝ) -
              softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1)^2) +
          softWeightX (E:=E) X goodExtra x *
            (softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1 -
              softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1)^2 +
          softWeightX (E:=E) X goodExtra x *
            (softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1 -
              expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X))^2 +
          softWeightX (E:=E) X goodExtra x *
            (((x.2.1.card : ℝ) - (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 2))^2 +
          softWeightX (E:=E) X goodExtra x *
            (((x.2.2.2.card : ℝ) - countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ))))^2 +
          2 * (softWeightX (E:=E) X goodExtra x *
              (((softVarSizeℕ (softFilled (defectsInStatus (softBlockEdges E) X) x.1 x.2.2.1) : ℝ) -
                softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1) *
              (softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1 -
                softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1)) +
            softWeightX (E:=E) X goodExtra x *
              (((softVarSizeℕ (softFilled (defectsInStatus (softBlockEdges E) X) x.1 x.2.2.1) : ℝ) -
                softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1) *
              (softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1 -
                expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X))) +
            softWeightX (E:=E) X goodExtra x *
              (((softVarSizeℕ (softFilled (defectsInStatus (softBlockEdges E) X) x.1 x.2.2.1) : ℝ) -
                softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1) *
              ((x.2.1.card : ℝ) - (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 2)) +
            softWeightX (E:=E) X goodExtra x *
              (((softVarSizeℕ (softFilled (defectsInStatus (softBlockEdges E) X) x.1 x.2.2.1) : ℝ) -
                softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1) *
              ((x.2.2.2.card : ℝ) - countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ)))) +
            softWeightX (E:=E) X goodExtra x *
              ((softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1 -
                softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1) *
              (softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1 -
                expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X))) +
            softWeightX (E:=E) X goodExtra x *
              ((softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1 -
                softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1) *
              ((x.2.1.card : ℝ) - (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 2)) +
            softWeightX (E:=E) X goodExtra x *
              ((softMF (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1 -
                softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1) *
              ((x.2.2.2.card : ℝ) - countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ)))) +
            softWeightX (E:=E) X goodExtra x *
              ((softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1 -
                expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X)) *
              ((x.2.1.card : ℝ) - (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 2)) +
            softWeightX (E:=E) X goodExtra x *
              ((softChCenter (a:=a) (b:=b) (q:=q) (r:=r) (defectsInStatus (softBlockEdges E) X) x.1 -
                expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X)) *
              ((x.2.2.2.card : ℝ) - countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ)))) +
            softWeightX (E:=E) X goodExtra x *
              (((x.2.1.card : ℝ) - (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 2) *
              ((x.2.2.2.card : ℝ) - countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ))))) := by
      intro x
      rw [hdecomp x]
      ring
    rw [Finset.sum_congr rfl (fun x _ => hexp x)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hc_f_diag, hc_f_move, hc_f_clause,
      hc_f_extra, hc_d_move, hc_d_clause, hc_d_extra, hc_m_clause, hc_m_extra, hc_c_extra,
      mul_zero, add_zero]
  rw [htot]
  have hRHS : (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x) *
        (2 * (∑ v, (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2)) +
          711^2 * (∑ v ∈ isolatedBadBlocks (softBlockEdges E) X, ((expanderWidths m a b v : ℝ))^2) +
          (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 4 +
          countSecondMoment goodExtra (fun e : Finset Xtra => (e.card : ℝ))
            (countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ)))) =
      (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x) *
          (∑ v, (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2)) +
        (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x) *
          (∑ v, (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2)) +
        (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x) *
          (711^2 * (∑ v ∈ isolatedBadBlocks (softBlockEdges E) X, ((expanderWidths m a b v : ℝ))^2)) +
        (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x) *
          ((Fintype.card (ExpanderClauses E q r 48) : ℝ) / 4) +
        (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x) *
          countSecondMoment goodExtra (fun e : Finset Xtra => (e.card : ℝ))
            (countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ))) := by ring
  rw [hRHS]
  linarith [hfill2, hdiag2, hmove2, hclause2.le, hextra2.le]
