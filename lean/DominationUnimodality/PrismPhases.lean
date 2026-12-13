module

public import DominationUnimodality.PrismWindows
public import DominationUnimodality.OrdinaryWindowCorrections
import Mathlib.Tactic.Linarith

/-! Transfer ordinary reference family estimates to two valleys on a prism. -/

@[expose] public section

namespace DominationUnimodality

open Finset
set_option synthInstance.maxSize 1024

noncomputable def prismStart (μ g : ℝ) := ⌊μ - g / 10⌋₊
noncomputable def prismWidth (g : ℝ) := ⌊g / 5⌋₊ + 1

noncomputable def prismWindow (μ g : ℝ) : Finset ℕ :=
  lowerWindow μ g ∩ Icc (prismStart μ g) (prismStart μ g + prismWidth g)

theorem mem_prismWindow_of_abs_le {center gap : ℝ} {k : ℕ}
    (large : 64 ≤ gap) (near : |(k : ℝ) - center| ≤ 3 * (gap / 32)) :
    k ∈ prismWindow center gap := by
  refine mem_inter.mpr ⟨mem_lowerWindow_of_abs_le large near, mem_Icc.mpr ⟨?_,?_⟩⟩
  · apply Nat.floor_le_of_le
    linarith [(abs_le.mp near).1]
  · unfold prismStart prismWidth
    have h : (k:ℝ) < (⌊center-gap/10⌋₊ : ℝ) + (⌊gap/5⌋₊ : ℝ) + 2 := by
      linarith [Nat.sub_one_lt_floor (center-gap/10), Nat.sub_one_lt_floor (gap/5),
        (abs_le.mp near).2]
    have hk : k < ⌊center-gap/10⌋₊ + ⌊gap/5⌋₊ + 2 := by exact_mod_cast h
    omega

theorem prismWindow_separated {μ ν : ℝ} (nonneg : 0 ≤ μ) (large : 64 ≤ ν-μ) :
    prismStart μ (ν-μ) + 4 * prismWidth (ν-μ) + 1 < prismStart ν (ν-μ) := by
  unfold prismStart prismWidth
  have left : (⌊μ-(ν-μ)/10⌋₊ : ℝ) ≤ μ := by
    by_cases h : 0 ≤ μ-(ν-μ)/10
    · linarith [Nat.floor_le h]
    · rw [Nat.floor_of_nonpos (by linarith : μ-(ν-μ)/10 ≤ 0), Nat.cast_zero]
      exact nonneg
  have h : (⌊μ-(ν-μ)/10⌋₊ : ℝ) + 4*((⌊(ν-μ)/5⌋₊ : ℝ) + 1) + 1 <
      (⌊ν-(ν-μ)/10⌋₊ : ℝ) := by
    linarith [Nat.sub_one_lt_floor (ν-(ν-μ)/10), Nat.floor_le (by linarith : 0 ≤ (ν-μ)/5)]
  exact_mod_cast h

private theorem prism_count {W : Type*} [DecidableEq W] (S F : Finset (Finset W)) (z : ℕ)
    (μ g : ℝ) (valid : ∀ s ∈ F, s ∈ S) (correction : 31*S.card ≤ 32*z)
    (mass : 12*z ≤ 25*F.card)
    (window : 49*F.card ≤ 50*(F.filter fun s => s.card ∈ prismWindow μ g).card) :
    9*S.card ≤ 20*(S.filter fun s =>
      s.card ∈ Icc (prismStart μ g) (prismStart μ g + prismWidth g)).card := by
  have sub : (F.filter fun s => s.card ∈ prismWindow μ g) ⊆
      S.filter (fun s => s.card ∈ Icc (prismStart μ g) (prismStart μ g + prismWidth g)) := by
    intro s hs
    obtain ⟨h,k⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨valid s h,(mem_inter.mp k).2⟩
  have := card_le_card sub
  omega

private theorem wider_count {W : Type*} (F : Finset (Finset W)) (μ g : ℝ)
    (window : 49*F.card ≤ 50*(F.filter fun s => s.card ∈ prismWindow μ g).card) :
    7*F.card ≤ 8*(F.filter fun s => s.card ∈ lowerWindow μ g).card := by
  have h := card_le_card (show (F.filter fun s => s.card ∈ prismWindow μ g) ⊆
      F.filter (fun s => s.card ∈ lowerWindow μ g) from fun _ hs =>
    mem_filter.mpr ⟨(mem_filter.mp hs).1,(mem_inter.mp (mem_filter.mp hs).2).1⟩)
  omega

variable {V C P A : Type*} [Fintype V] [Fintype C] [Fintype P] [Fintype A]
  [DecidableEq V] [DecidableEq C] [DecidableEq P] [DecidableEq A] [Nonempty P]

theorem ordinaryAnchor_prism_of_reference_phases (N : C → Finset V)
    (enoughAnchors : 5 ≤ Fintype.card A)
    (low high : Finset (Finset ((V ⊕ P) ⊕ (C ⊕ A))))
    (μ ν : ℝ) (nonneg : 0 ≤ μ) (large : 64 ≤ ν - μ)
    (lowValid : ∀ s ∈ low, ordinaryAnchorReference N s ∧ s.toLeft.toLeft.Nonempty)
    (highValid : ∀ s ∈ high, ordinaryAnchorReference N s ∧ s.toLeft.toLeft.Nonempty)
    (low_mass : 12 * (univ.filter (ordinaryAnchorReference (P := P) (A := A) N)).card ≤ 25 * low.card)
    (high_mass : 12 * (univ.filter (ordinaryAnchorReference (P := P) (A := A) N)).card ≤ 25 * high.card)
    (low_window : 49 * low.card ≤ 50 * (low.filter fun s => s.card ∈ prismWindow μ (ν-μ)).card)
    (high_window : 49 * high.card ≤ 50 * (high.filter fun s => s.card ∈ prismWindow ν (ν-μ)).card) :
    let G := anchoredClauseGraph (P:=P) (A:=A) N
    (¬ UnimodalThrough (dominationPolynomial G true).coeff (Fintype.card ((V ⊕ P) ⊕ (C ⊕ A)))) ∧
    TwoValleysThrough (dominationPolynomial (prismGraph G) false).coeff
      (Fintype.card (Bool × ((V ⊕ P) ⊕ (C ⊕ A)))) := by
  constructor
  · exact ordinaryAnchor_not_unimodal_of_reference_phases N enoughAnchors low high μ ν nonneg large
      lowValid highValid (by omega) (by omega) (wider_count _ _ _ low_window)
      (wider_count _ _ _ high_window)
  · have correction := card_ordinaryAnchor_le_reference (P:=P) N enoughAnchors
    apply prism_twoValleys _ (Sum.elim (fun _ => false) (fun _ => true)) _
      _ _ _ (prismWindow_separated nonneg large)
    · exact prism_count _ low _ μ (ν-μ) (fun s hs => mem_filter.mpr ⟨mem_univ _,
        hits_of_ordinaryAnchorReference N s (lowValid s hs).1 (lowValid s hs).2⟩)
        correction low_mass low_window
    · exact prism_count _ high _ ν (ν-μ) (fun s hs => mem_filter.mpr ⟨mem_univ _,
        hits_of_ordinaryAnchorReference N s (highValid s hs).1 (highValid s hs).2⟩)
        correction high_mass high_window
    · rintro (x|x) (y|y) h <;> first | exact False.elim h | simp

end DominationUnimodality
