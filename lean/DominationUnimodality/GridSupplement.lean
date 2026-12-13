module

public import DominationUnimodality.GridIntervalBounds
public meta import DominationUnimodality.GridIntervalBounds
public import DominationUnimodality.GridWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact replay of the equal-width window comparisons in certificates.txt. -/

@[expose] public section

namespace DominationUnimodality.GridBall.Family

open Finset
set_option synthInstance.maxSize 1024

theorem IntervalEstimate.valley {f : Family} {w i j k L U : ℕ}
    (h : f.IntervalEstimate w i j k L U) (gap : U < L)
    (pos : 0 < w) (enough : w ≤ i+1) (ij : i+w ≤ j) (jk : j+w ≤ k) :
    ∃ a b c, a < b ∧ b < c ∧ f.target.coeff b < min (f.target.coeff a) (f.target.coeff c) := by
  have sep : U * f.ratio < L * f.ratio :=
    mul_lt_mul_of_pos_right (by exact_mod_cast gap) (lt_of_lt_of_le zero_lt_one h.larger)
  have less (x : ℕ) (outer : L * f.ratio ≤ 1000000 * f.intervalMass w x) :
      (∑ l ∈ Icc (j+1-w) j, f.target.coeff l) < ∑ l ∈ Icc (x+1-w) x, f.target.coeff l := by
    have ht := lt_of_mul_lt_mul_left (h.middle.trans_lt (sep.trans_le outer)) (by norm_num)
    unfold intervalMass scaled at ht
    have hh := (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < 2^f.degree)).mp ht
    exact_mod_cast hh
  apply strictValley_of_window_sums f.target.coeff (Icc (i+1-w) i) (Icc (j+1-w) j)
    (Icc (k+1-w) k) _ _ _ _ _ (less i h.left) (less k h.right)
  · exact ⟨j, mem_Icc.mpr ⟨by omega,le_rfl⟩⟩
  · simp only [Nat.card_Icc]; omega
  · simp only [Nat.card_Icc]; omega
  · intro a ha b hb
    simp only [mem_Icc] at ha hb
    omega
  · intro a ha b hb
    simp only [mem_Icc] at ha hb
    omega

structure IntervalCertificate (f : Family) (n d w i j k L U : ℕ) : Prop where
  geometry : f.Geometry n d
  estimates : f.IntervalEstimate w i j k L U
  nonunimodal : ¬ UnimodalThrough f.target.coeff n

theorem certifyIntervals (f : Family) (r : Request) (n d w L U : ℕ)
    (sizes : 2 ≤ f.m ∧ 0 < f.p ∧ 0 < f.q ∧ f.order = n ∧ f.b+1 = d)
    (kind : f.ordinary = false ∧ f.bipartite = false)
    (grid : 2*(r.t+1) ≤ r.N ∧ 0 < r.T)
    (windows : 0 < w ∧ w ≤ r.i+1 ∧ r.i+w ≤ r.j ∧ r.j+w ≤ r.k ∧ r.k ≤ n ∧ U < L)
    (check : f.checkIntervals r w L U = true) :
    f.IntervalCertificate n d w r.i r.j r.k L U := by
  obtain ⟨hm,hp,hq,rfl,rfl⟩ := sizes
  obtain ⟨pos,enough,ij,jk,_,gap⟩ := windows
  have h := f.intervalEstimate r w L U hm hp hq kind.1 grid.1 grid.2 enough
    (by omega) (by omega) check
  refine ⟨f.geometry hm hp hq,h,?_⟩
  obtain ⟨a,b,c,ab,bc,strict⟩ := h.valley gap pos enough ij jk
  apply not_unimodalThrough_of_strictValley ab bc _ strict
  have hc := lt_of_le_of_lt (Nat.zero_le _) (lt_min_iff.mp strict).2
  simp only [target,kind.2,Bool.false_eq_true,ite_false,dominationPolynomial_coeff,rankCount] at hc
  obtain ⟨s,hs⟩ := card_pos.mp hc
  have size := (mem_powersetCard.mp ((mem_filter.mp hs).1 : s ∈ univ.powersetCard c)).2
  rw [← size]
  have card := card_le_univ s
  rw [cyclicSplit_order] at card
  simpa [order,kind.2] using card

theorem supplementalSplit5 :
    (Family.mk 377 23 247 4 false false).IntervalCertificate 4664621 5 4039
      2338665 2342705 2346745 379403 377044 :=
  certifyIntervals _ ⟨17281,51,540,2338665,2342705,2346745⟩ 4664621 5 4039 379403 377044
    (by decide) (by decide) (by decide) (by decide) (by native_decide)

theorem supplementalSplit10 :
    (Family.mk 1793 26 9218 9 false false).IntervalCertificate 1008246932 10 61117
      504177333 504238453 504299573 380274 380140 :=
  certifyIntervals _ ⟨254025,52,7939,504177333,504238453,504299573⟩ 1008246932 10 61117 380274 380140
    (by decide) (by decide) (by decide) (by decide) (by native_decide)

end DominationUnimodality.GridBall.Family
