module

public import DominationUnimodality.PairCounts
public import DominationUnimodality.BundleLaws
import Mathlib.Tactic.Linarith

/-! Size variance for the extra choices in the total-domination realizations. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem countMean_univ_subsets :
    countMean univ (fun T : Finset V => (T.card : ℝ)) = (Fintype.card V : ℝ)/2 := by
  let e := Equiv.finsetCongr (Fintype.equivFin V)
  have eq : (fun T : Finset (Fin (Fintype.card V)) => (T.card : ℝ)) ∘ e =
      (fun T : Finset V => (T.card : ℝ)) := by
    funext T
    simp [e]
  rw [← eq, countMean_equiv, countMean_allBundle_size]

omit [DecidableEq V] in
theorem countVariance_univ_subsets :
    countSecondMoment univ (fun T : Finset V => (T.card : ℝ))
      (countMean univ (fun T : Finset V => (T.card : ℝ))) = (Fintype.card V : ℝ)/4 := by
  let e := Equiv.finsetCongr (Fintype.equivFin V)
  rw [countMean_univ_subsets, countSecondMoment]
  have eq : (fun T : Finset (Fin (Fintype.card V)) => ((T.card : ℝ) - (Fintype.card V : ℝ)/2)^2) ∘ e =
      (fun T : Finset V => ((T.card : ℝ) - (Fintype.card V : ℝ)/2)^2) := by
    funext T
    simp [e]
  rw [← eq, countMean_equiv]
  exact countVariance_allBundle (Fintype.card V)

omit [DecidableEq V] in
theorem countVariance_nonempty_right_extension {d : ℕ} (hd : 0 < d) :
    let F := (univ : Finset (Finset (V ⊕ Fin d))).filter (fun T => T.toRight.Nonempty)
    let size (T : Finset (V ⊕ Fin d)) := (T.card : ℝ)
    countSecondMoment F size (countMean F size) ≤ (Fintype.card V + d : ℝ)/4 := by
  let F := (univ : Finset (Finset (V ⊕ Fin d))).filter (fun T => T.toRight.Nonempty)
  let A := (univ : Finset (Finset (Fin d))).filter Finset.Nonempty
  let e := (Finset.sumEquiv (α:=V) (β:=Fin d)).toEquiv
  have shape : F.map e.toEmbedding = (univ : Finset (Finset V)) ×ˢ A := by
    ext x
    rw [mem_map_equiv]
    simp [e, F, A]
  have size (T : Finset (V ⊕ Fin d)) :
      ((e T).1.card : ℝ) + (e T).2.card = T.card := by
    exact_mod_cast (card_toLeft_add_card_toRight (u := T))
  have eq : (fun x : Finset V × Finset (Fin d) => (x.1.card : ℝ) + x.2.card) ∘ e.toEmbedding =
      (fun T : Finset (V ⊕ Fin d) => (T.card : ℝ)) := funext size
  have A0 : A.Nonempty := ⟨{⟨0, hd⟩}, mem_filter.mpr ⟨mem_univ _, singleton_nonempty _⟩⟩
  have μ := countMean_pair_sum (univ : Finset (Finset V)) A univ_nonempty A0
    (fun T => (T.card : ℝ)) (fun T => (T.card : ℝ))
  rw [← shape, countMean_map, eq] at μ
  have variance := countSecondMoment_pair_sum (univ : Finset (Finset V)) A univ_nonempty A0
    (fun T => (T.card : ℝ)) (fun T => (T.card : ℝ))
  rw [← shape, countSecondMoment_map, eq, ← μ, countVariance_univ_subsets] at variance
  change countSecondMoment F (fun T => (T.card : ℝ)) (countMean F (fun T => (T.card : ℝ))) ≤ _
  rw [variance]
  have h := countVariance_nonemptyBundle hd
  dsimp only at h
  change countSecondMoment A (fun T => (T.card : ℝ)) (countMean A (fun T => (T.card : ℝ))) ≤ _ at h
  linarith only [h]

end DominationUnimodality
