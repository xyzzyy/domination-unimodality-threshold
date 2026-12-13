module

public import DominationUnimodality.SoftBalance
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-! The change in a soft family when one new bundle is allowed. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {B I : Type*} [DecidableEq B] [DecidableEq I] [Fintype I]

/-- Count the empty bundles of the pattern in each block. -/
def bundlePatternCounts (block : B → I) (P : Finset B) (i : I) : ℕ :=
  (P.filter fun b => block b = i).card

/-- The bad blocks have a positive number of empty bundles. -/
def bundlePatternStatus (block : B → I) (P : Finset B) : Finset I :=
  univ.filter fun i => 0 < bundlePatternCounts block P i

/-- Total normalized weight of all empty-bundle patterns in a status family. -/
noncomputable def bundlePatternFamilyWeight (E : Finset (I × I)) (block : B → I) (z : I → ℝ)
    (t : ℝ) (available : Finset B) (family : Finset (Finset I)) : ℝ :=
  ∑ P ∈ available.powerset.filter (fun P => bundlePatternStatus block P ∈ family),
    emptyPatternWeight E z t (bundlePatternCounts block P)

omit [Fintype I] in
theorem bundlePatternCounts_insert (block : B → I) (P : Finset B) (b : B) (hb : b ∉ P) :
    bundlePatternCounts block (insert b P) =
      Function.update (bundlePatternCounts block P) (block b) (bundlePatternCounts block P (block b)+1) := by
  funext i
  by_cases h : block b = i
  · subst i
    rw [Function.update_self]
    simp [bundlePatternCounts, filter_insert, hb]
  · rw [Function.update_of_ne (Ne.symm h)]
    simp [bundlePatternCounts, filter_insert, h]

/-- Adding a bundle preserves the weight in every family. The increase
in any family is at most the bundle odds times the previous total weight. -/
theorem bundlePatternFamilyWeight_insert (E : Finset (I × I)) (block : B → I) (z : I → ℝ)
    (t : ℝ) (available : Finset B) (family : Finset (Finset I)) (b : B) (hb : b ∉ available)
    (z0 : ∀ i, 0 ≤ z i) (t0 : 0 ≤ t) :
    bundlePatternFamilyWeight E block z t available family ≤
      bundlePatternFamilyWeight E block z t (insert b available) family ∧
    bundlePatternFamilyWeight E block z t (insert b available) family -
      bundlePatternFamilyWeight E block z t available family ≤
        z (block b) * bundlePatternFamilyWeight E block z t available univ := by
  let w (P : Finset B) := emptyPatternWeight E z t (bundlePatternCounts block P)
  have w0 (P) : 0 ≤ w P := emptyPatternWeight_nonneg E z z0 t _
  have disjoint : Disjoint available.powerset (available.powerset.image (insert b)) := by
    refine disjoint_left.mpr fun P hP hPi => ?_
    obtain ⟨Q, _, rfl⟩ := mem_image.mp hPi
    exact hb ((mem_powerset.mp hP) (mem_insert_self _ _))
  have inj : (available.powerset : Set (Finset B)).InjOn (insert b) := by
    intro P hp Q hq h
    have erase := congrArg (fun T : Finset B => T.erase b) h
    simpa [erase_insert, notMem_of_mem_powerset_of_notMem hp hb,
      notMem_of_mem_powerset_of_notMem hq hb] using erase
  have enlarge : bundlePatternFamilyWeight E block z t (insert b available) family =
      bundlePatternFamilyWeight E block z t available family +
        ∑ P ∈ available.powerset.filter (fun P => bundlePatternStatus block (insert b P) ∈ family),
          w (insert b P) := by
    unfold bundlePatternFamilyWeight
    rw [powerset_insert, filter_union, sum_union (disjoint.mono (filter_subset _ _) (filter_subset _ _))]
    congr 1
    rw [show (available.powerset.image (insert b)).filter
        (fun P => bundlePatternStatus block P ∈ family) =
        (available.powerset.filter (fun P => bundlePatternStatus block (insert b P) ∈ family)).image
          (insert b) by
      ext P
      simp only [mem_filter, mem_image]
      aesop]
    rw [sum_image]
    exact fun P hP Q hQ => inj ((mem_filter.mp hP).1) ((mem_filter.mp hQ).1)
  have addLe : (∑ P ∈ available.powerset.filter (fun P => bundlePatternStatus block (insert b P) ∈ family),
      w (insert b P)) ≤
      z (block b) * bundlePatternFamilyWeight E block z t available univ := by
    rw [bundlePatternFamilyWeight, show available.powerset.filter
        (fun P => bundlePatternStatus block P ∈ (univ : Finset (Finset I))) = available.powerset by simp,
      mul_sum]
    change _ ≤ ∑ P ∈ available.powerset, z (block b) * w P
    calc
      _ ≤ ∑ P ∈ available.powerset, w (insert b P) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun P _ _ => w0 _)
      _ ≤ _ := by
        apply sum_le_sum
        intro P hP
        have hp := notMem_of_mem_powerset_of_notMem hP hb
        unfold w
        rw [bundlePatternCounts_insert _ _ _ hp]
        exact emptyPatternWeight_update_le E z z0 t0 _ _
  constructor
  · rw [enlarge]
    exact le_add_of_nonneg_right (sum_nonneg fun P _ => w0 _)
  · rwa [enlarge, add_sub_cancel_left]

end DominationUnimodality
