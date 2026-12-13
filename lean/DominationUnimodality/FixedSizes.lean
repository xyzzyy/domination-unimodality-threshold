module

public import DominationUnimodality.Counting
public import DominationUnimodality.Harris
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparing Bernoulli sampling with a uniform sample at a fixed rank. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The mass at a rank in a binomial distribution. -/
def binomialMass (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * (p ^ k * (1 - p) ^ (n - k))

/-- The mean of a statistic under a uniform choice of a set of size `k`. -/
noncomputable def rankAverage (f : Finset α → ℝ) (k : ℕ) : ℝ :=
  (∑ s ∈ (univ : Finset α).powersetCard k, f s) / (Fintype.card α).choose k

/-- The fraction of sets of size `k` where the event holds. -/
noncomputable def rankFraction (Valid : Finset α → Prop) [DecidablePred Valid] (k : ℕ) : ℝ :=
  (rankCount Valid k : ℝ) / (Fintype.card α).choose k

omit [DecidableEq α] in
theorem rankAverage_indicator (Valid : Finset α → Prop) [DecidablePred Valid] (k : ℕ) :
    rankAverage (fun s => if Valid s then 1 else 0) k = rankFraction Valid k := by
  simp [rankAverage, rankFraction, rankCount, rank]

omit [DecidableEq α] in
theorem rankAverage_nonneg {f : Finset α → ℝ} (hf : ∀ s, 0 ≤ f s) (k : ℕ) :
    0 ≤ rankAverage f k :=
  div_nonneg (sum_nonneg fun s _ => hf s) (by positivity)

omit [DecidableEq α] in
theorem rankFraction_nonneg (Valid : Finset α → Prop) [DecidablePred Valid] (k : ℕ) :
    0 ≤ rankFraction Valid k := by
  unfold rankFraction
  positivity

omit [DecidableEq α] in
/-- Group a product-weighted sum according to the size of its input set. -/
theorem sum_bernoulliWeight_mul_eq_sum_rankAverage (p : ℝ) (f : Finset α → ℝ) :
    ∑ s : Finset α, bernoulliWeight p s * f s =
      ∑ k ∈ range (Fintype.card α + 1), binomialMass (Fintype.card α) p k * rankAverage f k := by
  have regroup := sum_fiberwise_of_maps_to
    (s := (univ : Finset (Finset α))) (t := range (Fintype.card α + 1))
    (g := Finset.card) (fun s _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ s)))
      (fun s : Finset α => bernoulliWeight p s * f s)
  rw [← regroup]
  apply sum_congr rfl
  intro k hk
  have hcard : (univ.filter fun s : Finset α => s.card = k) =
      (univ : Finset α).powersetCard k := by
    ext s
    simp [mem_powersetCard]
  rw [hcard]
  have hn : k ≤ Fintype.card α := Nat.le_of_lt_succ (mem_range.mp hk)
  have choose_ne : ((Fintype.card α).choose k : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hn)
  have factor : binomialMass (Fintype.card α) p k * rankAverage f k =
      (p ^ k * (1 - p) ^ (Fintype.card α - k)) *
        ∑ s ∈ (univ : Finset α).powersetCard k, f s := by
    unfold binomialMass rankAverage
    field_simp
  rw [factor, mul_sum]
  apply sum_congr rfl
  intro s hs
  simp [bernoulliWeight, (mem_powersetCard.mp hs).2]


/-- The normalization of the binomial masses. -/
theorem sum_binomialMass (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n + 1), binomialMass n p k = 1 := by
  simpa [binomialMass, mul_comm, mul_left_comm, mul_assoc] using
    (add_pow p (1 - p) n).symm.trans (by rw [add_sub_cancel]; simp)

omit [DecidableEq α] in
/-- Decompose an event probability into the binomial mixture of its rank fractions. -/
theorem bernoulliMass_eq_sum_rankFraction
    (Valid : Finset α → Prop) [DecidablePred Valid] (p : ℝ) :
    bernoulliMass p Valid =
      ∑ k ∈ range (Fintype.card α + 1), binomialMass (Fintype.card α) p k * rankFraction Valid k := by
  simpa only [bernoulliMass, mul_ite, mul_one, mul_zero, rankAverage_indicator] using
    sum_bernoulliWeight_mul_eq_sum_rankAverage p (fun s => if Valid s then 1 else 0)

/-- Adjacent binomial coefficients satisfy the same edge-count identity as the full ranks. -/
theorem rank_card_balance (n k : ℕ) :
    (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
  simpa [Nat.mul_comm] using Nat.choose_succ_right_eq n k


/-- The normalised count of an upward-closed event is nondecreasing on adjacent ranks. -/
theorem rankFraction_le_succ (Valid : Finset α → Prop) [DecidablePred Valid]
    (upward : Monotone Valid) {k : ℕ} (hk : k < Fintype.card α) :
    rankFraction Valid k ≤ rankFraction Valid (k + 1) := by
  have hcount : (Fintype.card α - k) * rankCount Valid k ≤
      (k + 1) * rankCount Valid (k + 1) := by
    rw [rankCount, ← rank_edge_count Valid upward]
    calc
      _ ≤ ∑ s ∈ rank Valid (k + 1), (k + 1) := by
        apply sum_le_sum
        intro s hs
        exact (card_filter_le s _).trans_eq (mem_rank.mp hs).1
      _ = _ := by simp [Nat.mul_comm, rankCount]
  have hchoose : 0 < ((Fintype.card α).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk.le
  have hchoose' : 0 < ((Fintype.card α).choose (k + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hk' : 0 < (k : ℝ) + 1 := by positivity
  have bal := congrArg (Nat.cast : ℕ → ℝ) (rank_card_balance (Fintype.card α) k)
  have hcast : (((Fintype.card α) - k : ℕ) : ℝ) * rankCount Valid k ≤
      ((k : ℝ) + 1) * rankCount Valid (k + 1) := by exact_mod_cast hcount
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at bal
  unfold rankFraction
  apply (div_le_div_iff₀ hchoose hchoose').mpr
  apply (mul_le_mul_iff_right₀ hk').mp
  calc
    _ = (((Fintype.card α) - k : ℕ) : ℝ) * rankCount Valid k *
        ((Fintype.card α).choose k : ℝ) := by
          linear_combination (rankCount Valid k : ℝ) * bal
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_right hcast hchoose.le using 1
      ring

theorem rankFraction_le_of_le (Valid : Finset α → Prop) [DecidablePred Valid]
    (upward : Monotone Valid) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ Fintype.card α) :
    rankFraction Valid j ≤ rankFraction Valid k := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hjk ih => exact (ih (Nat.le_of_succ_le hk)).trans (rankFraction_le_succ Valid upward hk)

theorem binomialMass_nonneg {n k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ binomialMass n p k :=
  mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _))

omit [DecidableEq α] in
/-- Compare the likelihood of a set at two sampling rates using the exponential. -/
theorem bernoulliWeight_le_mul_exp {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 < q) (hq' : q < 1) (s : Finset α) :
    bernoulliWeight p s ≤ bernoulliWeight q s *
      Real.exp ((q - p) * ((Fintype.card α : ℝ) * q - s.card) / (q * (1 - q))) := by
  have hqc : 0 < 1 - q := sub_pos.mpr hq'
  have hfirst : p ≤ q * Real.exp ((p - q) / q) := by
    calc
      p = q * ((p - q) / q + 1) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hq.le
  have hsecond : 1 - p ≤ (1 - q) * Real.exp ((q - p) / (1 - q)) := by
    calc
      1 - p = (1 - q) * ((q - p) / (1 - q) + 1) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hqc.le
  have hexponent :
      (s.card : ℝ) * ((p - q) / q) +
        ((Fintype.card α - s.card : ℕ) : ℝ) * ((q - p) / (1 - q)) =
      (q - p) * ((Fintype.card α : ℝ) * q - s.card) / (q * (1 - q)) := by
    rw [Nat.cast_sub (card_le_univ s)]
    field_simp
    ring
  unfold bernoulliWeight
  calc
    _ ≤ (q * Real.exp ((p - q) / q)) ^ s.card *
        ((1 - q) * Real.exp ((q - p) / (1 - q))) ^ (Fintype.card α - s.card) :=
      mul_le_mul (pow_le_pow_left₀ hp hfirst _) (pow_le_pow_left₀ (sub_nonneg.mpr hp') hsecond _)
        (pow_nonneg (sub_nonneg.mpr hp') _) (pow_nonneg (mul_nonneg hq.le (Real.exp_nonneg _)) _)
    _ = _ := by
      rw [mul_pow, mul_pow, mul_mul_mul_comm, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
        ← Real.exp_add, hexponent]

omit [DecidableEq α] in
/-- If the two rates are far enough below the target rank, bound the upper tail at the
smaller rate by the validity mass at the larger rate. -/
theorem bernoulliMass_valid_above_le
    (Valid : Finset α → Prop) [DecidablePred Valid]
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : 0 < q) (hq' : q < 1)
    (k : ℕ) (hgap : 1 ≤ (q - p) * ((k : ℝ) - (Fintype.card α : ℝ) * q)) :
    bernoulliMass p (fun s => Valid s ∧ k < s.card) ≤
      Real.exp (-4) * bernoulliMass q Valid := by
  rw [bernoulliMass, bernoulliMass, mul_sum]
  apply sum_le_sum
  intro s _
  by_cases hValid : Valid s
  · by_cases hrank : k < s.card
    · simp only [hValid, hrank, true_and, ite_true]
      rw [mul_comm (Real.exp (-4))]
      refine (bernoulliWeight_le_mul_exp hp (hpq.trans hq'.le) hq hq' s).trans ?_
      apply mul_le_mul_of_nonneg_left _ (bernoulliWeight_nonneg hq.le hq'.le s)
      apply Real.exp_le_exp.mpr
      apply (div_le_iff₀ (mul_pos hq (sub_pos.mpr hq'))).mpr
      have hgap' : 1 ≤ (q - p) * ((s.card : ℝ) - (Fintype.card α : ℝ) * q) :=
        hgap.trans (mul_le_mul_of_nonneg_left
          (sub_le_sub_right (by exact_mod_cast hrank.le) _) (sub_nonneg.mpr hpq))
      nlinarith [sq_nonneg (q - 1 / 2)]
    · simpa [hValid, hrank] using
        mul_nonneg (Real.exp_nonneg (-4)) (bernoulliWeight_nonneg hq.le hq'.le s)
  · simp [hValid]

/-- The valid mass at ranks at most `k` is at most the fraction of valid `k`-sets. -/
theorem bernoulliMass_valid_atMost_le_rankFraction
    (Valid : Finset α → Prop) [DecidablePred Valid] (upward : Monotone Valid)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {k : ℕ} (hk : k ≤ Fintype.card α) :
    bernoulliMass p (fun s => Valid s ∧ s.card ≤ k) ≤ rankFraction Valid k := by
  rw [bernoulliMass_eq_sum_rankFraction, ← one_mul (rankFraction Valid k),
    ← sum_binomialMass (Fintype.card α) p, sum_mul]
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (binomialMass_nonneg hp hp')
  by_cases hj : j ≤ k
  · have hrank : rank (fun s : Finset α => Valid s ∧ s.card ≤ k) j = rank Valid j := by
      ext s
      simp only [mem_rank]
      aesop
    simpa only [rankFraction, rankCount, hrank] using rankFraction_le_of_le Valid upward hj hk
  · have hrank : rank (fun s : Finset α => Valid s ∧ s.card ≤ k) j = ∅ := by
      ext s
      simp only [mem_rank, notMem_empty, iff_false]
      aesop
    simpa only [rankFraction, rankCount, hrank, card_empty, Nat.cast_zero, zero_div] using
      rankFraction_nonneg Valid k

/-- A likelihood-ratio estimate compares the validity mass with the fraction of valid
sets at the target rank. -/
theorem bernoulliMass_le_two_rankFraction
    (Valid : Finset α → Prop) [DecidablePred Valid] (upward : Monotone Valid)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : 0 < q) (hq' : q < 1)
    {k : ℕ} (hk : k ≤ Fintype.card α)
    (hgap : 1 ≤ (q - p) * ((k : ℝ) - (Fintype.card α : ℝ) * q))
    (hclose : bernoulliMass q Valid ≤ 2 * bernoulliMass p Valid) :
    bernoulliMass p Valid ≤ 2 * rankFraction Valid k := by
  have h_exp : Real.exp (-4 : ℝ) ≤ 1 / 4 := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    nlinarith [Real.add_one_le_exp 4]
  have tail := bernoulliMass_valid_above_le Valid hp hpq hq hq' k hgap
  have lower := bernoulliMass_valid_atMost_le_rankFraction Valid upward hp (hpq.trans hq'.le) hk
  have decomp : bernoulliMass p Valid =
      bernoulliMass p (fun s => Valid s ∧ s.card ≤ k) +
      bernoulliMass p (fun s => Valid s ∧ k < s.card) := by
    simp only [bernoulliMass, ← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    by_cases hV : Valid s
    · obtain h | h := le_or_gt s.card k
      · simp [hV, h, not_lt_of_ge h]
      · simp [hV, h, not_le_of_gt h]
    · simp [hV]
  have hhalf : bernoulliMass p (fun s => Valid s ∧ k < s.card) ≤
      (1 / 4) * (2 * bernoulliMass p Valid) := tail.trans
        ((mul_le_mul_of_nonneg_left hclose (Real.exp_nonneg _)).trans
          (mul_le_mul_of_nonneg_right h_exp (hclose.trans' (by
            unfold bernoulliMass
            apply sum_nonneg
            intro s _
            split
            · exact bernoulliWeight_nonneg hq.le hq'.le s
            · exact le_rfl))))
  linarith


/-- Remove one marked success from a binomial sample. -/
theorem binomialMass_mul_rank_succ (n k : ℕ) (p : ℝ) :
    binomialMass (n + 1) p (k + 1) * ((k : ℝ) + 1) =
      ((n : ℝ) + 1) * p * binomialMass n p k := by
  have hchoose : (((n + 1).choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) =
      ((n : ℝ) + 1) * n.choose k := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
  unfold binomialMass
  rw [show n + 1 - (k + 1) = n - k by omega, pow_succ]
  linear_combination (p ^ k * p * (1 - p) ^ (n - k)) * hchoose

theorem sum_binomialMass_mul_rank_succ (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    ∑ k ∈ range (n + 2), binomialMass (n + 1) p k * (k : ℝ) * f k =
      (((n : ℝ) + 1) * p) * ∑ k ∈ range (n + 1), binomialMass n p k * f (k + 1) := by
  rw [show n + 2 = (n + 1) + 1 by rfl, sum_range_succ', mul_sum]
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one, binomialMass_mul_rank_succ]
  apply sum_congr rfl
  intro k _
  ring

/-- The mean of the binomial distribution. -/
theorem sum_binomialMass_mul_rank (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n + 1), binomialMass n p k * (k : ℝ) = n * p := by
  cases n with
  | zero => simp
  | succ n =>
    simpa [sum_binomialMass] using sum_binomialMass_mul_rank_succ n p (fun _ => 1)

/-- The second factorial moment of the binomial distribution. -/
theorem sum_binomialMass_mul_rank_mul_pred (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n + 1), binomialMass n p k * (k : ℝ) * ((k : ℝ) - 1) =
      n * ((n : ℝ) - 1) * p^2 := by
  cases n with
  | zero => simp
  | succ n =>
    have h := sum_binomialMass_mul_rank_succ n p (fun j => (j : ℝ) - 1)
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, sum_binomialMass_mul_rank] at h
    convert h using 1
    push_cast
    ring

/-- The variance of the binomial distribution. -/
theorem sum_binomialMass_mul_sq_centered (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n + 1), binomialMass n p k * ((k : ℝ) - n * p)^2 =
      n * p * (1 - p) := by
  calc
    _ = ∑ k ∈ range (n + 1),
        (binomialMass n p k * (k : ℝ) * ((k : ℝ) - 1) +
          (1 - 2 * (n : ℝ) * p) * (binomialMass n p k * k) +
          ((n : ℝ) * p)^2 * binomialMass n p k) := by
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
        sum_binomialMass_mul_rank_mul_pred, sum_binomialMass_mul_rank, sum_binomialMass]
      ring

/-- Binomial mass outside a set of ranks lies below the Chebyshev bound if every
excluded rank is separated from the mean by at least `t`. -/
theorem binomialMass_tail_bound (n : ℕ) {p t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 < t)
    (Excluded : ℕ → Prop) [DecidablePred Excluded]
    (hsep : ∀ k ≤ n, Excluded k → t ≤ |(k : ℝ) - n * p|) :
    ∑ k ∈ (range (n + 1)).filter Excluded, binomialMass n p k ≤ n * p * (1 - p) / t^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
  rw [sum_mul, ← sum_binomialMass_mul_sq_centered]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
    (filter_subset Excluded (range (n + 1))) (fun k _ _ => by
      exact mul_nonneg (binomialMass_nonneg hp hp') (sq_nonneg _)))
  intro k hk
  obtain ⟨hrange, hexc⟩ := mem_filter.mp hk
  have hs := hsep k (Nat.le_of_lt_succ (mem_range.mp hrange)) hexc
  apply mul_le_mul_of_nonneg_left _ (binomialMass_nonneg hp hp')
  simpa only [sq_abs] using pow_le_pow_left₀ ht.le hs 2

/-- The mass of any rank window that contains all ranks within distance `t` of the
mean, for `t² ≥ n`. -/
theorem three_quarters_le_binomialMass_window (n : ℕ) {p t : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 < t) (htn : (n : ℝ) ≤ t^2)
    (Good : ℕ → Prop) [DecidablePred Good]
    (hsep : ∀ k ≤ n, ¬ Good k → t ≤ |(k : ℝ) - n * p|) :
    3 / 4 ≤ ∑ k ∈ (range (n + 1)).filter Good, binomialMass n p k := by
  have htail := binomialMass_tail_bound n hp hp' ht (fun k => ¬ Good k) hsep
  have hprod : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hquarter : (n : ℝ) * p * (1 - p) / t^2 ≤ 1 / 4 := by
    apply (div_le_iff₀ (sq_pos_of_pos ht)).mpr
    have := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (n : ℝ) by positivity)
    nlinarith only [this, htn]
  have decomp := sum_filter_add_sum_filter_not (s := range (n + 1)) Good (binomialMass n p)
  rw [sum_binomialMass] at decomp
  linarith [htail.trans hquarter]

end DominationUnimodality
