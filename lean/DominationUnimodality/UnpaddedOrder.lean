module

public import DominationUnimodality.TotalLowerBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two-sided order bounds for unpadded witnesses. The number of copies
may grow with the degree. This is useful for independent blow-ups. -/

@[expose] public section

namespace DominationUnimodality

open Finset

theorem NearBundleTarget.lower_count {s q : ℕ} (width : 0 < s) (cost : NearBundleTarget s q) :
    2^s ≤ q := by
  let r := (1/2:ℝ)^s
  have small : r ≤ 1/2 := by
    simpa only [r, pow_one] using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) width
  have pos : 0 < r := by unfold r; positivity
  have hc : bundleLogCost s ≤ 2*r := by
    refine (bundleLogCost_bounds (show r < 1 by linarith)).2.trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 1-r)]
    nlinarith
  have lower : 1 ≤ (q:ℝ)*r := by
    linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg q), cost.1, Real.log_two_gt_d9]
  unfold r at lower
  rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity), one_mul] at lower
  exact_mod_cast lower

namespace Unpadded

def K : ℕ := 300000000000
def blocks (d t : ℕ) : ℕ := K * (t * 2^d / d^2 + 1)

theorem blocks_large (d t : ℕ) : 80 ≤ blocks d t := by
  exact (show 80 ≤ K by decide).trans (Nat.le_mul_of_pos_right K (Nat.succ_pos _))

theorem square_le_pow {d : ℕ} (hd : 4 ≤ d) : d^2 ≤ 2^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih => rw [pow_succ 2 d]; nlinarith

theorem blocks_bounds {d t : ℕ} (hd : 4 ≤ d) (ht : 0 < t) :
    K * (t * 2^d) ≤ blocks d t * d^2 ∧
    blocks d t * d^2 ≤ 2*K * (t * 2^d) := by
  have pos : 0 < d^2 := by positivity
  have h : d^2 ≤ t * 2^d := (square_le_pow hd).trans (Nat.le_mul_of_pos_left _ ht)
  unfold blocks
  rw [Nat.mul_assoc]
  constructor
  · exact Nat.mul_le_mul_left K (Nat.lt_mul_div_succ (t * 2^d) pos |>.le.trans_eq (Nat.mul_comm _ _))
  · rw [mul_comm 2 K, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self (t * 2^d) (d^2)
    omega

variable {m q a b d t : ℕ} {r : Fin m → ℕ}

theorem clause_min (E : Finset (Fin m × Fin m)) (diag : ∀ i, (i,i) ∈ E)
    (hp : 0 < a) (hr : 0 < b) (qc : NearBundleTarget a q)
    (rc : ∀ j, NearBundleTarget b (r j)) (t : ℕ) :
    m*t*2^(a+b) ≤ Fintype.card (ExpanderClauses E q r t) := by
  have count : m ≤ E.card := by
    let D := univ.image (fun i : Fin m => (i,i))
    have sub : D ⊆ E := by
      intro e he
      obtain ⟨i, _, rfl⟩ := mem_image.mp he
      exact diag i
    have card : D.card = m := by
      rw [show D = _ from rfl, card_image_of_injective _ (by intro i j h; exact (Prod.mk.inj h).1)]
      simp
    exact card.symm.trans_le (card_le_card sub)
  rw [expanderClauses_card, pow_add]
  calc
    _ = m * (2^a * 2^b * t) := by ring
    _ ≤ E.card * (2^a * 2^b * t) := Nat.mul_le_mul_right _ count
    _ = ∑ _e ∈ E, 2^a * 2^b * t := by simp
    _ ≤ _ := sum_le_sum fun e _ => Nat.mul_le_mul_right _
      (Nat.mul_le_mul (qc.lower_count hp) ((rc e.2).lower_count hr))

theorem order_upper (E : Finset (Fin m × Fin m)) (hm : 0 < m)
    (hd : 12 ≤ d) (ht : 0 < t) (qc : NearBundleTarget (d/3) q)
    (rc : ∀ j, NearBundleTarget (d-d/3) (r j))
    (bound : E.card ≤ (2*262144+1)*m) :
    Fintype.card (ExpanderVariables m (d/3) (d-d/3) q r) +
      Fintype.card (ExpanderClauses E q r t) + (d+t) ≤ m * K * (t * 2^d) := by
  obtain ⟨widths,hl,hr⟩ := lowerScaling_bundleWidths hd
  have h := expanderCore_order_bound E (Q:=710) (t:=t) hm widths hl hr
    (qc.upper_count (by omega)) (fun j => (rc j).upper_count (by omega)) bound
  let c := 2*710+t*(2*262144+1)*710^2+1
  have hcost : c + t ≤ K*t := by unfold c K; omega
  have e : t ≤ m*t*2^d :=
    (Nat.le_mul_of_pos_left _ hm).trans (Nat.le_mul_of_pos_right _ (by positivity))
  calc
    _ ≤ m*c*2^d + t := by
      exact le_trans (by omega) (Nat.add_le_add_right h t)
    _ ≤ m*c*2^d + m*t*2^d := Nat.add_le_add_left e _
    _ = m*(c+t)*2^d := by ring
    _ ≤ m*(K*t)*2^d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcost)
    _ = _ := by ring

theorem amplitude {n : ℕ} (hd : 4 ≤ d) (ht : 0 < t)
    (bound : n ≤ blocks d t * K * (t * 2^d)) :
    8192*(n:ℝ) ≤ (100*(blocks d t:ℝ)*d)^2 := by
  have h : n ≤ (blocks d t * d)^2 := calc
    _ ≤ blocks d t * (K * (t * 2^d)) := by rwa [← mul_assoc]
    _ ≤ blocks d t * (blocks d t * d^2) :=
      Nat.mul_le_mul_left _ (blocks_bounds hd ht).1
    _ = _ := by ring
  have h' : (n:ℝ) ≤ ((blocks d t:ℝ) * d)^2 := by exact_mod_cast h
  nlinarith only [h', Nat.cast_nonneg (α:=ℝ) n]

theorem order_bounds {n : ℕ} (hd : 4 ≤ d) (ht : 0 < t)
    (lower : blocks d t*t*2^d ≤ n) (upper : n ≤ blocks d t*K*(t*2^d)) :
    K*t^2*4^d ≤ n*d^2 ∧ n*d^2 ≤ 2*K^2*t^2*4^d := by
  have four : 4^d = (2^d)^2 := by rw [← pow_mul, mul_comm, pow_mul]; rfl
  rw [four]
  obtain ⟨lo,hi⟩ := blocks_bounds hd ht
  constructor
  · calc
      _ = K*(t*2^d)*(t*2^d) := by ring
      _ ≤ blocks d t*d^2*(t*2^d) := Nat.mul_le_mul_right _ lo
      _ = blocks d t*t*2^d*d^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ lower
  · calc
      _ ≤ blocks d t*K*(t*2^d)*d^2 := Nat.mul_le_mul_right _ upper
      _ = blocks d t*d^2*(K*(t*2^d)) := by ring
      _ ≤ 2*K*(t*2^d)*(K*(t*2^d)) := Nat.mul_le_mul_right _ hi
      _ = _ := by ring

end Unpadded
end DominationUnimodality
