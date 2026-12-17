module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Product telescope bound with fair-factor decay, and the centered fair
Bernoulli characteristic bound, for the exact finite witnesses. -/

@[expose] public section

namespace DominationUnimodality.LocalLimit

open Finset Set

/-- The cosine is at most the Gaussian with the same second-order term. -/
private lemma cos_le_exp_neg_half_sq {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ Real.pi / 2) :
    Real.cos u ≤ Real.exp (-(u ^ 2 / 2)) := by
  rcases hu.eq_or_lt with rfl | hult
  · rw [Real.cos_pi_div_two]
    exact (Real.exp_pos _).le
  · let U : Set ℝ := Set.Ico 0 (Real.pi / 2)
    let f : ℝ → ℝ := fun x => Real.log (Real.cos x) + x ^ 2 / 2
    have hhalf : 0 < Real.pi / 2 := by positivity
    have hcospos : ∀ x ∈ U, 0 < Real.cos x := by
      intro x hx
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩
    have hderiv : ∀ x ∈ U, HasDerivAt f (x - Real.tan x) x := by
      intro x hx
      have hlog : HasDerivAt (fun y => Real.log (Real.cos y))
          (-Real.sin x / Real.cos x) x :=
        (Real.hasDerivAt_cos x).log (hcospos x hx).ne'
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
        simpa using ((hasDerivAt_id x).pow 2).div_const (2 : ℝ)
      have hsum := hlog.add hsq
      have htan : -Real.sin x / Real.cos x + x = x - Real.tan x := by
        rw [Real.tan_eq_sin_div_cos]
        ring
      rw [htan] at hsum
      exact hsum
    have hanti : AntitoneOn f U := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun x => x - Real.tan x) (convex_Ico 0 (Real.pi / 2))
      · intro x hx
        exact (hderiv x hx).continuousAt.continuousWithinAt
      · intro x hx
        exact (hderiv x (interior_subset hx)).hasDerivWithinAt
      · intro x hx
        have hxU := interior_subset hx
        obtain ⟨hx0, hxlt⟩ := hxU
        have htan := Real.le_tan hx0 hxlt
        show x - Real.tan x ≤ 0
        linarith
    have h0mem : (0 : ℝ) ∈ U := ⟨le_rfl, hhalf⟩
    have humem : u ∈ U := ⟨hu0, hult⟩
    have hle := hanti h0mem humem hu0
    simp only [f, Real.cos_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, add_zero] at hle
    have hupos : 0 < Real.cos u := hcospos u humem
    calc
      Real.cos u = Real.exp (Real.log (Real.cos u)) := (Real.exp_log hupos).symm
      _ ≤ Real.exp (-(u ^ 2 / 2)) := by
          apply Real.exp_le_exp.mpr
          linarith

/-- The centered fair characteristic function decays like a Gaussian. -/
theorem norm_centered_fair_le_exp_neg {t : ℝ} (ht : |t| ≤ Real.pi) :
    ‖(Complex.exp (↑t * Complex.I / 2) + Complex.exp (-↑t * Complex.I / 2)) / 2‖
      ≤ Real.exp (-t ^ 2 / 8) := by
  have harg1 : (↑t * Complex.I / 2 : ℂ) = ↑(t / 2) * Complex.I := by
    push_cast
    ring
  have harg2 : (-↑t * Complex.I / 2 : ℂ) = -↑(t / 2) * Complex.I := by
    push_cast
    ring
  have hcos_eq : (Complex.exp (↑t * Complex.I / 2) + Complex.exp (-↑t * Complex.I / 2)) / 2
      = ((Real.cos (t / 2) : ℝ) : ℂ) := by
    rw [harg1, harg2, ← Complex.two_cos, Complex.ofReal_cos]
    field_simp
  rw [hcos_eq, Complex.norm_real, Real.norm_eq_abs]
  have habs := abs_le.mp ht
  have hcos_nonneg : 0 ≤ Real.cos (t / 2) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> linarith [Real.pi_pos]
  rw [abs_of_nonneg hcos_nonneg]
  have hu0 : 0 ≤ |t| / 2 := by positivity
  have hu : |t| / 2 ≤ Real.pi / 2 := by linarith [ht, Real.pi_pos]
  have hbound := cos_le_exp_neg_half_sq hu0 hu
  have hcosabs : Real.cos (t / 2) = Real.cos (|t| / 2) := by
    have h1 : |t / 2| = |t| / 2 := by
      rw [abs_div]
      norm_num
    rw [← h1, Real.cos_abs]
  rw [hcosabs]
  refine hbound.trans_eq ?_
  congr 1
  rw [div_pow, sq_abs]
  ring

private lemma norm_prod_le_exp_pow {ι : Type*} [DecidableEq ι] {fair : Finset ι}
    {w : ι → ℂ} {t : ℝ} (s : Finset ι)
    (h1 : ∀ i, ‖w i‖ ≤ 1) (hfair : ∀ i ∈ fair, ‖w i‖ ≤ Real.exp (-t ^ 2 / 8)) :
    ‖∏ i ∈ s, w i‖ ≤ (Real.exp (-t ^ 2 / 8)) ^ (fair ∩ s).card := by
  set c : ℝ := Real.exp (-t ^ 2 / 8) with hc_def
  calc
    ‖∏ i ∈ s, w i‖ = ∏ i ∈ s, ‖w i‖ := norm_prod s w
    _ ≤ ∏ i ∈ s, (if i ∈ fair then c else 1) := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact norm_nonneg _
        · intro i _
          by_cases hi : i ∈ fair
          · simp only [hi, ite_true]
            exact hfair i hi
          · simp only [hi, ite_false]
            exact h1 i
    _ = c ^ (fair ∩ s).card := by
        rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.prod_const,
          Finset.inter_comm s fair]

private lemma norm_prod_sub_prod_le_exp_pow_mul_sum {ι : Type*} [DecidableEq ι]
    {fair : Finset ι} {z y : ι → ℂ} {e : ι → ℝ} {t : ℝ}
    (hz1 : ∀ i, ‖z i‖ ≤ 1) (hy1 : ∀ i, ‖y i‖ ≤ 1)
    (hzf : ∀ i ∈ fair, ‖z i‖ ≤ Real.exp (-t ^ 2 / 8))
    (hyf : ∀ i ∈ fair, ‖y i‖ ≤ Real.exp (-t ^ 2 / 8))
    (hdiff : ∀ i, ‖z i - y i‖ ≤ e i) (s : Finset ι) :
    ‖(∏ i ∈ s, z i) - ∏ i ∈ s, y i‖
      ≤ (Real.exp (-t ^ 2 / 8)) ^ ((fair ∩ s).card - 1) * ∑ i ∈ s, e i := by
  set c : ℝ := Real.exp (-t ^ 2 / 8) with hc_def
  have hc0 : 0 ≤ c := Real.exp_nonneg _
  have hc1 : c ≤ 1 := by
    have h : -t ^ 2 / 8 ≤ 0 := by
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      linarith
    calc
      c = Real.exp (-t ^ 2 / 8) := rfl
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr h
      _ = 1 := Real.exp_zero
  have he_nonneg : ∀ i, 0 ≤ e i := fun i => (norm_nonneg _).trans (hdiff i)
  induction s using Finset.induction with
  | empty =>
      simp
  | insert a s ha ih =>
      have hdecomp : (∏ i ∈ insert a s, z i) - (∏ i ∈ insert a s, y i)
          = (∏ i ∈ s, z i) * (z a - y a)
            + y a * ((∏ i ∈ s, z i) - (∏ i ∈ s, y i)) := by
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        ring
      have hprod_le : ‖∏ i ∈ s, z i‖ ≤ c ^ (fair ∩ s).card :=
        norm_prod_le_exp_pow s hz1 hzf
      have hsum_nonneg : 0 ≤ ∑ i ∈ s, e i :=
        Finset.sum_nonneg fun i _ => he_nonneg i
      by_cases haf : a ∈ fair
      · have hinter : fair ∩ insert a s = insert a (fair ∩ s) :=
          Finset.inter_insert_of_mem haf
        have hcard : (fair ∩ insert a s).card - 1 = (fair ∩ s).card := by
          rw [hinter, Finset.card_insert_of_notMem, Nat.add_sub_cancel]
          simp [ha]
        rw [hcard]
        have hA : ‖∏ i ∈ s, z i‖ * ‖z a - y a‖ ≤ c ^ (fair ∩ s).card * e a :=
          mul_le_mul hprod_le (hdiff a) (norm_nonneg _) (pow_nonneg hc0 _)
        have hpow_le : c * c ^ ((fair ∩ s).card - 1) ≤ c ^ (fair ∩ s).card := by
          cases hm : (fair ∩ s).card with
          | zero =>
              simp [hc1]
          | succ k =>
              rw [Nat.add_sub_cancel]
              exact le_of_eq (pow_succ' c k).symm
        have hB : ‖y a‖ * ‖(∏ i ∈ s, z i) - ∏ i ∈ s, y i‖
            ≤ c ^ (fair ∩ s).card * ∑ i ∈ s, e i := by
          calc
            ‖y a‖ * ‖(∏ i ∈ s, z i) - ∏ i ∈ s, y i‖
                ≤ c * (c ^ ((fair ∩ s).card - 1) * ∑ i ∈ s, e i) :=
                mul_le_mul (hyf a haf) ih (norm_nonneg _) hc0
            _ = (c * c ^ ((fair ∩ s).card - 1)) * ∑ i ∈ s, e i := by ring
            _ ≤ c ^ (fair ∩ s).card * ∑ i ∈ s, e i :=
                mul_le_mul_of_nonneg_right hpow_le hsum_nonneg
        calc
          ‖(∏ i ∈ insert a s, z i) - ∏ i ∈ insert a s, y i‖
              = ‖(∏ i ∈ s, z i) * (z a - y a)
                  + y a * ((∏ i ∈ s, z i) - ∏ i ∈ s, y i)‖ := by rw [hdecomp]
          _ ≤ ‖(∏ i ∈ s, z i) * (z a - y a)‖
                + ‖y a * ((∏ i ∈ s, z i) - ∏ i ∈ s, y i)‖ := norm_add_le _ _
          _ = ‖∏ i ∈ s, z i‖ * ‖z a - y a‖
                + ‖y a‖ * ‖(∏ i ∈ s, z i) - ∏ i ∈ s, y i‖ := by
                rw [norm_mul, norm_mul]
          _ ≤ c ^ (fair ∩ s).card * e a
                + c ^ (fair ∩ s).card * ∑ i ∈ s, e i := add_le_add hA hB
          _ = c ^ (fair ∩ s).card * ∑ i ∈ insert a s, e i := by
                rw [Finset.sum_insert ha]
                ring
      · have hinter : fair ∩ insert a s = fair ∩ s :=
          Finset.inter_insert_of_notMem haf
        have hcard : (fair ∩ insert a s).card - 1 = (fair ∩ s).card - 1 := by
          rw [hinter]
        rw [hcard]
        have hpow_le : c ^ (fair ∩ s).card ≤ c ^ ((fair ∩ s).card - 1) :=
          pow_le_pow_of_le_one hc0 hc1 (Nat.sub_le _ _)
        have hA : ‖∏ i ∈ s, z i‖ * ‖z a - y a‖
            ≤ c ^ ((fair ∩ s).card - 1) * e a := by
          calc
            ‖∏ i ∈ s, z i‖ * ‖z a - y a‖ ≤ c ^ (fair ∩ s).card * e a :=
              mul_le_mul hprod_le (hdiff a) (norm_nonneg _) (pow_nonneg hc0 _)
            _ ≤ c ^ ((fair ∩ s).card - 1) * e a :=
              mul_le_mul_of_nonneg_right hpow_le (he_nonneg a)
        have hB : ‖y a‖ * ‖(∏ i ∈ s, z i) - ∏ i ∈ s, y i‖
            ≤ c ^ ((fair ∩ s).card - 1) * ∑ i ∈ s, e i := by
          calc
            ‖y a‖ * ‖(∏ i ∈ s, z i) - ∏ i ∈ s, y i‖
                ≤ 1 * (c ^ ((fair ∩ s).card - 1) * ∑ i ∈ s, e i) :=
                mul_le_mul (hy1 a) ih (norm_nonneg _) zero_le_one
            _ = c ^ ((fair ∩ s).card - 1) * ∑ i ∈ s, e i := one_mul _
        calc
          ‖(∏ i ∈ insert a s, z i) - ∏ i ∈ insert a s, y i‖
              = ‖(∏ i ∈ s, z i) * (z a - y a)
                  + y a * ((∏ i ∈ s, z i) - ∏ i ∈ s, y i)‖ := by rw [hdecomp]
          _ ≤ ‖(∏ i ∈ s, z i) * (z a - y a)‖
                + ‖y a * ((∏ i ∈ s, z i) - ∏ i ∈ s, y i)‖ := norm_add_le _ _
          _ = ‖∏ i ∈ s, z i‖ * ‖z a - y a‖
                + ‖y a‖ * ‖(∏ i ∈ s, z i) - ∏ i ∈ s, y i‖ := by
                rw [norm_mul, norm_mul]
          _ ≤ c ^ ((fair ∩ s).card - 1) * e a
                + c ^ ((fair ∩ s).card - 1) * ∑ i ∈ s, e i := add_le_add hA hB
          _ = c ^ ((fair ∩ s).card - 1) * ∑ i ∈ insert a s, e i := by
                rw [Finset.sum_insert ha]
                ring

/-- Telescope bound for a product of complex factors. Every telescope term
retains all but at most one fair factor. -/
theorem norm_prod_sub_prod_le_exp_mul_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {fair : Finset ι} {z y : ι → ℂ} {e : ι → ℝ} {t : ℝ}
    (hz1 : ∀ i, ‖z i‖ ≤ 1) (hy1 : ∀ i, ‖y i‖ ≤ 1)
    (hzf : ∀ i ∈ fair, ‖z i‖ ≤ Real.exp (-t ^ 2 / 8))
    (hyf : ∀ i ∈ fair, ‖y i‖ ≤ Real.exp (-t ^ 2 / 8))
    (hdiff : ∀ i, ‖z i - y i‖ ≤ e i) :
    ‖(∏ i, z i) - ∏ i, y i‖
      ≤ Real.exp (-(((fair.card - 1 : ℕ) : ℝ) / 8) * t ^ 2) * ∑ i, e i := by
  have h := norm_prod_sub_prod_le_exp_pow_mul_sum hz1 hy1 hzf hyf hdiff
    (Finset.univ : Finset ι)
  rw [Finset.inter_univ] at h
  have hexp : Real.exp (-(((fair.card - 1 : ℕ) : ℝ) / 8) * t ^ 2)
      = (Real.exp (-t ^ 2 / 8)) ^ (fair.card - 1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp]
  exact h

end DominationUnimodality.LocalLimit
