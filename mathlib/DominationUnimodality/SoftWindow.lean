module

public import DominationUnimodality.SoftVariance
public import DominationUnimodality.SoftCoupling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

namespace DominationUnimodality

variable {m a b q : ℕ} {r : Fin m → ℕ} {E : Finset (Fin m × Fin m)}

/-- Per-status window mass for the reference size: on one light status
fiber, at least 49/50 of the coupled weight has `softSSize`
within `Δ / 16` of the coupled mean `softYMean`. The variance budget
hypothesis `hVar` is discharged in `OrdinaryTransfer` from the expander
parameter choices. -/
theorem softSSize_window_mass {Xtra : Type*} [Fintype Xtra] [DecidableEq Xtra] {D M : ℕ}
    (hwidth14 : ∀ v, 14 ≤ expanderWidths m a b v)
    (hnum_le : ∀ v, expanderBundleNumbers q r v ≤ 710 * 2^(expanderWidths m a b v))
    (hqpos : ∀ v, 0 < expanderBundleNumbers q r v)
    (hwidth_d : ∀ v, expanderWidths m a b v ≤ D)
    (X : Finset (Fin m ⊕ Fin m)) (goodExtra : Finset (Finset Xtra))
    (hgood : goodExtra.Nonempty) (hD : 0 < D) (hM : 0 < M)
    (hXlight : 1024 * (defectsInStatus (softBlockEdges E) X).card < M)
    (hedgeBudget : 2 * 48 * (E.card : ℝ) ≤ (D:ℝ) * (M:ℝ) / 1024)
    (Δ : ℝ) (hΔ : 100 * (M:ℝ) * (D:ℝ) ≤ Δ)
    (hVar : 2 * (∑ v, (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2)) +
        711^2 * (∑ v ∈ isolatedBadBlocks (softBlockEdges E) X, ((expanderWidths m a b v : ℝ))^2) +
        (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 4 +
        countSecondMoment goodExtra (fun e : Finset Xtra => (e.card : ℝ))
          (countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ))) ≤ Δ^2 / 102400) :
    (49:ℝ) / 50 * (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x) ≤
      ∑ x ∈ Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
        |softSSize x - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X| ≤ Δ / 16),
        softWeightX (E:=E) X goodExtra x := by
  classical
  have hwidth0 : ∀ v, 0 < expanderWidths m a b v := fun v => by have h := hwidth14 v; omega
  set T : ℝ := ∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x with hTdef
  have hΔpos : (0:ℝ) < Δ := by
    have hmd : (0:ℝ) < (M:ℝ) * (D:ℝ) :=
      mul_pos (by exact_mod_cast hM) (by exact_mod_cast hD)
    linarith only [hΔ, hmd]
  have hTnn : 0 ≤ T := by
    apply Finset.sum_nonneg
    intro x _
    exact softWeightX_nonneg X goodExtra x
  have hvarbound : (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
        (softYSize (defectsInStatus (softBlockEdges E) X) x -
          softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X)^2) ≤ T * (Δ^2 / 102400) := by
    refine (softY_secondMoment_le (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) hwidth0 hnum_le X goodExtra).trans ?_
    exact mul_le_mul_of_nonneg_left hVar hTnn
  have hcheb : (Δ / 32)^2 *
        (∑ x ∈ Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
          Δ / 32 < |softYSize (defectsInStatus (softBlockEdges E) X) x -
            softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X|),
          softWeightX (E:=E) X goodExtra x) ≤ T * (Δ^2 / 102400) := by
    refine le_trans ?_ hvarbound
    calc (Δ / 32)^2 *
          (∑ x ∈ Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
            Δ / 32 < |softYSize (defectsInStatus (softBlockEdges E) X) x -
              softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X|),
            softWeightX (E:=E) X goodExtra x)
        = ∑ x ∈ Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
            Δ / 32 < |softYSize (defectsInStatus (softBlockEdges E) X) x -
              softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X|),
            softWeightX (E:=E) X goodExtra x * (Δ / 32)^2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          exact mul_comm _ _
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
            Δ / 32 < |softYSize (defectsInStatus (softBlockEdges E) X) x -
              softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X|),
            softWeightX (E:=E) X goodExtra x *
              (softYSize (defectsInStatus (softBlockEdges E) X) x -
                softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X)^2 := by
          apply Finset.sum_le_sum
          intro x hx
          have hxpos : Δ / 32 < |softYSize (defectsInStatus (softBlockEdges E) X) x -
              softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X| :=
            (Finset.mem_filter.mp hx).2
          have hsq : (Δ / 32)^2 ≤
              (softYSize (defectsInStatus (softBlockEdges E) X) x -
                softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X)^2 := by
            have h32 : (0:ℝ) < Δ / 32 := by linarith only [hΔpos]
            rw [sq_le_sq, abs_of_pos h32]
            exact hxpos.le
          exact mul_le_mul_of_nonneg_left hsq (softWeightX_nonneg X goodExtra x)
      _ ≤ ∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x *
            (softYSize (defectsInStatus (softBlockEdges E) X) x -
              softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X)^2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro x _ _
          exact mul_nonneg (softWeightX_nonneg X goodExtra x) (sq_nonneg _)
  have hm2 : (∑ x ∈ Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
        Δ / 32 < |softYSize (defectsInStatus (softBlockEdges E) X) x -
          softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X|),
        softWeightX (E:=E) X goodExtra x) ≤ T / 100 := by
    have hfactor : (Δ / 32)^2 = Δ^2 / 1024 := by ring
    have h16 : (Δ^2 / 1024) *
          (∑ x ∈ Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
            Δ / 32 < |softYSize (defectsInStatus (softBlockEdges E) X) x -
              softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X|),
            softWeightX (E:=E) X goodExtra x) ≤ (Δ^2 / 1024) * (T / 100) := by
      calc (Δ^2 / 1024) *
            (∑ x ∈ Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
              Δ / 32 < |softYSize (defectsInStatus (softBlockEdges E) X) x -
                softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X|),
              softWeightX (E:=E) X goodExtra x)
          = (Δ / 32)^2 *
            (∑ x ∈ Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
              Δ / 32 < |softYSize (defectsInStatus (softBlockEdges E) X) x -
                softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X|),
              softWeightX (E:=E) X goodExtra x) := by rw [hfactor]
        _ ≤ T * (Δ^2 / 102400) := hcheb
        _ = (Δ^2 / 1024) * (T / 100) := by ring
    exact le_of_mul_le_mul_left h16 (div_pos (pow_pos hΔpos 2) (by norm_num))
  have hm3 : (∑ x ∈ Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
        Δ / 32 < |softSSize x - softYSize (defectsInStatus (softBlockEdges E) X) x|),
        softWeightX (E:=E) X goodExtra x) ≤ T / 100 := by
    have h := softWeightX_change_le (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) hwidth14 hnum_le hqpos
      hwidth_d X goodExtra hgood hD hM hXlight hedgeBudget Δ hΔ
    rw [← hTdef] at h
    linarith only [h]
  have hbadle : (∑ x ∈ Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
        ¬ |softSSize x - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X| ≤ Δ / 16),
        softWeightX (E:=E) X goodExtra x) ≤ T / 50 := by
    have hsub : ∀ x : SoftCoupled m a b q r E Xtra,
        (¬ |softSSize x - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X| ≤ Δ / 16) →
        (Δ / 32 < |softYSize (defectsInStatus (softBlockEdges E) X) x -
            softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X|) ∨
          (Δ / 32 < |softSSize x - softYSize (defectsInStatus (softBlockEdges E) X) x|) := by
      intro x hx
      by_contra hcon
      push Not at hcon
      obtain ⟨h1, h2⟩ := hcon
      apply hx
      calc |softSSize x - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X|
          = |(softSSize x - softYSize (defectsInStatus (softBlockEdges E) X) x) +
              (softYSize (defectsInStatus (softBlockEdges E) X) x -
                softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X)| := by ring_nf
        _ ≤ |softSSize x - softYSize (defectsInStatus (softBlockEdges E) X) x| +
              |softYSize (defectsInStatus (softBlockEdges E) X) x -
                softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X| := abs_add_le _ _
        _ ≤ Δ / 16 := by linarith only [h1, h2]
    have hsubfin : Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
          ¬ |softSSize x - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X| ≤ Δ / 16) ⊆
        Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
          Δ / 32 < |softYSize (defectsInStatus (softBlockEdges E) X) x -
            softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X|) ∪
        Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
          Δ / 32 < |softSSize x - softYSize (defectsInStatus (softBlockEdges E) X) x|) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hsub x hx.2 with h | h
      · exact Or.inl ⟨Finset.mem_univ x, h⟩
      · exact Or.inr ⟨Finset.mem_univ x, h⟩
    have hunion : (∑ x ∈ Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
            Δ / 32 < |softYSize (defectsInStatus (softBlockEdges E) X) x -
              softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X|) ∪
          Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
            Δ / 32 < |softSSize x - softYSize (defectsInStatus (softBlockEdges E) X) x|),
          softWeightX (E:=E) X goodExtra x) ≤
        (∑ x ∈ Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
            Δ / 32 < |softYSize (defectsInStatus (softBlockEdges E) X) x -
              softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X|),
          softWeightX (E:=E) X goodExtra x) +
        (∑ x ∈ Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
            Δ / 32 < |softSSize x - softYSize (defectsInStatus (softBlockEdges E) X) x|),
          softWeightX (E:=E) X goodExtra x) := by
      have hset : Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
              Δ / 32 < |softYSize (defectsInStatus (softBlockEdges E) X) x -
                softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X|) ∪
            Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
              Δ / 32 < |softSSize x - softYSize (defectsInStatus (softBlockEdges E) X) x|) =
          Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
              Δ / 32 < |softYSize (defectsInStatus (softBlockEdges E) X) x -
                softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X|) ∪
            (Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
              Δ / 32 < |softSSize x - softYSize (defectsInStatus (softBlockEdges E) X) x|) \
            Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
              Δ / 32 < |softYSize (defectsInStatus (softBlockEdges E) X) x -
                softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X|)) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff]
        tauto
      have hdisj : Disjoint
          (Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
            Δ / 32 < |softYSize (defectsInStatus (softBlockEdges E) X) x -
              softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X|))
          (Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
              Δ / 32 < |softSSize x - softYSize (defectsInStatus (softBlockEdges E) X) x|) \
            Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
              Δ / 32 < |softYSize (defectsInStatus (softBlockEdges E) X) x -
                softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X|)) :=
        Finset.disjoint_left.mpr (fun x hx hx2 => (Finset.mem_sdiff.mp hx2).2 hx)
      rw [hset, Finset.sum_union hdisj]
      exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun x _ _ => softWeightX_nonneg X goodExtra x))
    calc (∑ x ∈ Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
            ¬ |softSSize x - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X| ≤ Δ / 16),
            softWeightX (E:=E) X goodExtra x)
        ≤ ∑ x ∈ Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
            Δ / 32 < |softYSize (defectsInStatus (softBlockEdges E) X) x -
              softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X|) ∪
          Finset.univ.filter (fun x : SoftCoupled m a b q r E Xtra =>
            Δ / 32 < |softSSize x - softYSize (defectsInStatus (softBlockEdges E) X) x|),
          softWeightX (E:=E) X goodExtra x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubfin
            (fun x _ _ => softWeightX_nonneg X goodExtra x)
      _ ≤ T / 50 := by linarith only [hunion, hm2, hm3]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun x : SoftCoupled m a b q r E Xtra =>
      |softSSize x - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) goodExtra X| ≤ Δ / 16)
    (fun x => softWeightX (E:=E) X goodExtra x)
  rw [← hTdef] at hsplit
  linarith only [hsplit, hbadle]
