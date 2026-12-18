module

public import DominationUnimodality.Valley
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Log-concave sequences on an interval, their unimodality, and closure
under convolution. -/

@[expose] public section

open Finset

namespace DominationUnimodality

/-- A sequence that is positive exactly on an interval and adjacent
log-concave everywhere. -/
structure IntervalLogConcave (a : ℕ → ℕ) (lo hi : ℕ) : Prop where
  pos : ∀ k, lo ≤ k → k ≤ hi → 0 < a k
  zero_out : ∀ k, k < lo ∨ hi < k → a k = 0
  adj : ∀ k, a k * a (k + 2) ≤ a (k + 1) * a (k + 1)

namespace IntervalLogConcave

variable {a : ℕ → ℕ} {lo hi : ℕ}

theorem pos_of_ne_zero (h : IntervalLogConcave a lo hi) {k : ℕ} (hk : a k ≠ 0) : lo ≤ k ∧ k ≤ hi := by
  constructor
  · by_contra hc
    exact hk (h.zero_out k (Or.inl (Nat.lt_of_not_ge hc)))
  · by_contra hc
    exact hk (h.zero_out k (Or.inr (Nat.lt_of_not_ge hc)))

/-- Ratios decrease: `a t * a (s+1) ≤ a (t+1) * a s` for `lo ≤ t ≤ s ≤ hi-1`. -/
theorem ratio_step (h : IntervalLogConcave a lo hi) : ∀ d t, lo ≤ t → t + d + 1 ≤ hi →
    a t * a (t + d + 1) ≤ a (t + 1) * a (t + d) := by
  intro d
  induction d with
  | zero =>
    intro t _ _
    simp [Nat.mul_comm]
  | succ d ih =>
    intro t ht0 ht1
    set s := t + d with hs
    have hs_eq : t + (d + 1) + 1 = s + 2 := by omega
    have hs1_eq : t + (d + 1) = s + 1 := by omega
    have hspos : 0 < a s := h.pos s (by omega) (by omega)
    have hadj := h.adj s
    have hih := ih t ht0 (by omega)
    have h1 := Nat.mul_le_mul_left (a t) hadj
    have h2 := Nat.mul_le_mul_right (a (s + 1)) hih
    have h3 : a s * (a t * a (s + 2)) ≤ a s * (a (t + 1) * a (s + 1)) := by
      calc a s * (a t * a (s + 2)) = a t * (a s * a (s + 2)) := by ring
        _ ≤ a t * (a (s + 1) * a (s + 1)) := h1
        _ = (a t * a (s + 1)) * a (s + 1) := by ring
        _ ≤ (a (t + 1) * a s) * a (s + 1) := h2
        _ = a s * (a (t + 1) * a (s + 1)) := by ring
    have h4 := Nat.le_of_mul_le_mul_left h3 hspos
    rw [hs_eq, hs1_eq]
    exact h4

/-- A strict drop propagates to the right. -/
theorem drop_propagates (h : IntervalLogConcave a lo hi) {t s : ℕ} (ht : lo ≤ t) (hts : t ≤ s) (hs1 : s + 1 ≤ hi)
    (hdrop : a (t + 1) < a t) : a (s + 1) < a s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts
  have hstep := h.ratio_step d t ht hs1
  have hspos : 0 < a (t + d) := h.pos (t + d) (by omega) (by omega)
  have htpos : 0 < a t := h.pos t ht (by omega)
  have hlt : a (t + 1) * a (t + d) < a t * a (t + d) :=
    (Nat.mul_lt_mul_right hspos).mpr hdrop
  have hcombined : a t * a (t + d + 1) < a t * a (t + d) := hstep.trans_lt hlt
  exact Nat.lt_of_mul_lt_mul_left hcombined

/-- An interval log-concave sequence has no strict valley. -/
theorem noStrictValley (h : IntervalLogConcave a lo hi) : NoStrictValley a := by
  apply noStrictValley_of_no_drop_before_rise
  intro i j hij hdrop
  have hi0 : 0 < a i := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz] at hdrop
    exact absurd hdrop (Nat.not_lt_zero _))
  obtain ⟨hlo, hhi⟩ := h.pos_of_ne_zero (Nat.pos_iff_ne_zero.mp hi0)
  by_cases hjhi : hi < j
  · rw [h.zero_out (j + 1) (Or.inr (by omega))]
    exact Nat.zero_le _
  by_cases hj1 : j + 1 ≤ hi
  · exact (h.drop_propagates hlo hij.le hj1 hdrop).le
  · have hj_eq : j = hi := by omega
    rw [hj_eq, h.zero_out (hi + 1) (Or.inr (Nat.lt_succ_self hi))]
    exact Nat.zero_le _

/-- The gap form of log-concavity. -/
theorem pf2_gap (h : IntervalLogConcave a lo hi) : ∀ s i k, lo ≤ i → i ≤ k → k + s ≤ hi →
    a i * a (k + s) ≤ a (i + s) * a k := by
  intro s
  induction s with
  | zero =>
    intro i k _ _ _
    simp
  | succ s ih =>
    intro i k hi0 hik hk1
    rcases eq_or_lt_of_le hik with rfl | hlt
    · exact le_of_eq (mul_comm _ _)
    have hstep : a i * a (k + s + 1) ≤ a (i + 1) * a (k + s) := by
      have h := h.ratio_step (k + s - i) i hi0 (by omega)
      rwa [show i + (k + s - i) + 1 = k + s + 1 by omega,
        show i + (k + s - i) = k + s by omega] at h
    have hih := ih (i + 1) k (by omega) hlt (by omega)
    have e1 : k + (s + 1) = k + s + 1 := by omega
    have e2 : i + (s + 1) = i + 1 + s := by omega
    rw [e1, e2]
    exact hstep.trans hih

/-- The four-term form of log-concavity on the interval. -/
theorem pf2 (h : IntervalLogConcave a lo hi) {i j k l : ℕ} (hi0 : lo ≤ i) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l)
    (hl1 : l ≤ hi) (hsum : i + l = j + k) : a i * a l ≤ a j * a k := by
  have h := h.pf2_gap (j - i) i k hi0 (hij.trans hjk) (by omega)
  rwa [show i + (j - i) = j by omega, show k + (j - i) = l by omega] at h

/-- The four-term form for all indices, using the zeros outside. -/
theorem pf2_all (h : IntervalLogConcave a lo hi) {i j k l : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l)
    (hsum : i + l = j + k) : a i * a l ≤ a j * a k := by
  by_cases hall : lo ≤ i ∧ l ≤ hi
  · exact h.pf2 hall.1 hij hjk hkl hall.2 hsum
  · simp only [not_and_or, not_le] at hall
    rcases hall with h1 | h2
    · rw [h.zero_out i (Or.inl h1)]
      simp
    · rw [h.zero_out l (Or.inr h2)]
      simp

end IntervalLogConcave

/-- Extend a natural sequence by zero to all integers. -/
def intExt (a : ℕ → ℕ) : ℤ → ℤ := fun k => if 0 ≤ k then (a k.toNat : ℤ) else 0

theorem intExt_nonneg (a : ℕ → ℕ) (k : ℤ) : 0 ≤ intExt a k := by
  unfold intExt
  split_ifs <;> positivity

theorem intExt_of_nonneg {a : ℕ → ℕ} {k : ℤ} (hk : 0 ≤ k) :
    intExt a k = (a k.toNat : ℤ) := by simp [intExt, hk]

theorem intExt_natCast (a : ℕ → ℕ) (n : ℕ) : intExt a (n : ℤ) = (a n : ℤ) := by
  simp [intExt]

/-- The four-term inequality for the extended sequence. -/
theorem pf2_int {a : ℕ → ℕ} {lo hi : ℕ} (h : IntervalLogConcave a lo hi)
    (p q r s : ℤ) (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) (hsum : p + s = q + r) :
    intExt a p * intExt a s ≤ intExt a q * intExt a r := by
  by_cases hp0 : 0 ≤ p
  · by_cases hs1 : s ≤ (hi : ℤ)
    · by_cases hlo : lo ≤ p.toNat
      · have h1 : p.toNat ≤ q.toNat := Int.toNat_le_toNat hpq
        have h2 : q.toNat ≤ r.toNat := Int.toNat_le_toNat hqr
        have h3 : r.toNat ≤ s.toNat := Int.toNat_le_toNat hrs
        have h4 : s.toNat ≤ hi := by
          have := Int.toNat_le_toNat hs1
          simpa using this
        have hsumN : p.toNat + s.toNat = q.toNat + r.toNat := by
          have hcast : ((p.toNat + s.toNat : ℕ) : ℤ) = ((q.toNat + r.toNat : ℕ) : ℤ) := by
            push_cast [Int.toNat_of_nonneg hp0, Int.toNat_of_nonneg (show (0 : ℤ) ≤ q by omega),
              Int.toNat_of_nonneg (show (0 : ℤ) ≤ r by omega),
              Int.toNat_of_nonneg (show (0 : ℤ) ≤ s by omega)]
            linarith [hsum]
          exact_mod_cast hcast
        have hnat := h.pf2 hlo h1 h2 h3 h4 hsumN
        rw [intExt_of_nonneg hp0, intExt_of_nonneg (show (0 : ℤ) ≤ q by omega),
          intExt_of_nonneg (show (0 : ℤ) ≤ r by omega),
          intExt_of_nonneg (show (0 : ℤ) ≤ s by omega)]
        exact_mod_cast hnat
      · rw [intExt_of_nonneg hp0, h.zero_out _ (Or.inl (by omega))]
        simp [mul_nonneg (intExt_nonneg a q) (intExt_nonneg a r)]
    · have hs0 : intExt a s = 0 := by
        rw [intExt_of_nonneg (show (0 : ℤ) ≤ s by omega)]
        have hgt : hi < s.toNat := by
          by_contra hc
          push Not at hc
          have h2 : ((s.toNat : ℕ) : ℤ) ≤ (hi : ℤ) := by exact_mod_cast hc
          rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ s by omega)] at h2
          exact hs1 h2
        rw [h.zero_out _ (Or.inr hgt)]
        simp
      rw [hs0, mul_zero]
      exact mul_nonneg (intExt_nonneg a q) (intExt_nonneg a r)
  · have hpz : intExt a p = 0 := by simp [intExt, hp0]
    rw [hpz, zero_mul]
    exact mul_nonneg (intExt_nonneg a q) (intExt_nonneg a r)

/-- Shifting the index in a sum over integers whose coefficients vanish at
both ends. -/
theorem sum_Icc_shift {A g : ℤ → ℤ} {ha : ℕ} {H : ℤ}
    (hH : (ha : ℤ) + 1 ≤ H) (hAlo : A (-1) = 0) (hAhi : ∀ i, (ha : ℤ) < i → A i = 0) :
    ∑ i ∈ Finset.Icc (-1) H, A (i + 1) * g i = ∑ i ∈ Finset.Icc (-1) H, A i * g (i - 1) := by
  have step1 : ∑ i ∈ Finset.Icc (-1) H, A (i + 1) * g i
      = ∑ i ∈ Finset.Icc 0 (H + 1), A i * g (i - 1) := by
    have himg : (Finset.Icc (-1) H).image (· + 1) = Finset.Icc 0 (H + 1) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨i, hi, rfl⟩
        omega
      · intro hx
        exact ⟨x - 1, by omega, by ring⟩
    rw [← himg, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro i _
      simp
    · intro x _ y _ hxy
      have h2 : x + 1 = y + 1 := hxy
      omega
  have step2 : ∑ i ∈ Finset.Icc 0 (H + 1), A i * g (i - 1)
      = ∑ i ∈ Finset.Icc 0 H, A i * g (i - 1) := by
    have hset : Finset.Icc (0 : ℤ) (H + 1) = insert (H + 1) (Finset.Icc 0 H) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hset, Finset.sum_insert (by simp), hAhi (H + 1) (by omega)]
    simp
  have step3 : ∑ i ∈ Finset.Icc (-1) H, A i * g (i - 1)
      = ∑ i ∈ Finset.Icc 0 H, A i * g (i - 1) := by
    have hset : Finset.Icc (-1 : ℤ) H = insert (-1) (Finset.Icc 0 H) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hset, Finset.sum_insert (by simp), hAlo]
    simp
  rw [step1, step2, ← step3]

/-- Convolution of two natural sequences. -/
def convSeq (a b : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2

theorem convSeq_eq_sum_range (a b : ℕ → ℕ) (n : ℕ) :
    convSeq a b n = ∑ i ∈ Finset.range (n + 1), a i * b (n - i) := by
  unfold convSeq
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * b j) n

theorem convSeq_int_eq_sum_Icc {a b : ℕ → ℕ} {H : ℤ} (n : ℕ) (hHn : (n : ℤ) ≤ H) :
    ((convSeq a b n : ℕ) : ℤ)
      = ∑ i ∈ Finset.Icc (-1) H, intExt a i * intExt b ((n : ℤ) - i) := by
  rw [convSeq_eq_sum_range]
  push_cast
  have hsub : Finset.Icc (0 : ℤ) (n : ℤ) ⊆ Finset.Icc (-1) H := by
    intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  rw [← Finset.sum_subset hsub (fun i hiIcc hiNot => ?_)]
  · have himg : (Finset.range (n + 1)).image (fun i : ℕ => (i : ℤ))
        = Finset.Icc 0 (n : ℤ) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨i, hi, rfl⟩
        refine ⟨by positivity, by exact_mod_cast Nat.lt_succ_iff.mp hi⟩
      · intro hx
        refine ⟨x.toNat, ?_, Int.toNat_of_nonneg hx.1⟩
        have hle : x.toNat ≤ n := by
          have := Int.toNat_le_toNat hx.2
          simpa using this
        omega
    have hsumimg : ∑ i ∈ Finset.Icc (0 : ℤ) (n : ℤ), intExt a i * intExt b ((n : ℤ) - i)
        = ∑ i ∈ Finset.range (n + 1), intExt a (i : ℤ) * intExt b ((n : ℤ) - (i : ℤ)) := by
      rw [← himg, Finset.sum_image]
      intro x _ y _ hxy
      exact_mod_cast (show ((x : ℤ)) = (y : ℤ) from hxy)
    rw [hsumimg]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hle : i ≤ n := Nat.lt_succ_iff.mp hi
    rw [← Int.ofNat_sub hle, intExt_natCast, intExt_natCast]
  · simp only [Finset.mem_Icc] at hiNot hiIcc
    by_cases h0 : (0 : ℤ) ≤ i
    · have hgt : (n : ℤ) < i := by
        by_contra hc
        exact hiNot ⟨h0, by omega⟩
      have hneg : ¬ (0 : ℤ) ≤ (n : ℤ) - i := by omega
      have hb0 : intExt b ((n : ℤ) - i) = 0 := by
        unfold intExt
        rw [ite_eq_right hneg]
      rw [hb0, mul_zero]
    · have hi_eq : i = -1 := by omega
      rw [hi_eq]
      simp [intExt]

/-- Convolution preserves interval log-concavity. The adjacent inequality is
the Cauchy-Binet expansion: the difference of the two products is a sum of
products of a nonpositive `a`-minor and a nonnegative `b`-minor. -/
theorem convSeq_intervalLogConcave {a b : ℕ → ℕ} {loa hia lob hib : ℕ}
    (ha : IntervalLogConcave a loa hia) (hb : IntervalLogConcave b lob hib)
    (hle1 : loa ≤ hia) (hle2 : lob ≤ hib) :
    IntervalLogConcave (convSeq a b) (loa + lob) (hia + hib) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk1 hk2
    set i := min hia (k - lob) with hi_def
    have hi1 : loa ≤ i := by omega
    have hi2 : i ≤ hia := by omega
    have hj1 : lob ≤ k - i := by omega
    have hj2 : k - i ≤ hib := by omega
    have hterm : 0 < a i * b (k - i) :=
      Nat.mul_pos (ha.pos i hi1 hi2) (hb.pos (k - i) hj1 hj2)
    have hle := Finset.single_le_sum_of_canonicallyOrdered
      (i := (i, k - i)) (s := Finset.antidiagonal k) (f := fun p : ℕ × ℕ => a p.1 * b p.2)
      (Finset.mem_antidiagonal.mpr (show i + (k - i) = k by omega))
    unfold convSeq
    exact hterm.trans_le hle
  · intro k hk
    unfold convSeq
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    by_cases h1 : loa ≤ p.1
    · by_cases h2 : p.1 ≤ hia
      · have hb0 : b p.2 = 0 := hb.zero_out p.2 (by rcases hk with hk | hk <;> omega)
        rw [hb0, mul_zero]
      · rw [ha.zero_out p.1 (Or.inr (by omega)), zero_mul]
    · rw [ha.zero_out p.1 (Or.inl (by omega)), zero_mul]
  · intro n
    set H : ℤ := ((hia + hib + n + 3 : ℕ) : ℤ) with hHdef
    have hH1 : (hia : ℤ) + 1 ≤ H := by
      rw [hHdef]
      exact_mod_cast (show hia + 1 ≤ hia + hib + n + 3 by omega)
    have hHn : (n : ℤ) ≤ H := by
      rw [hHdef]
      exact_mod_cast (show n ≤ hia + hib + n + 3 by omega)
    have hHn1 : ((n + 1 : ℕ) : ℤ) ≤ H := by
      rw [hHdef]
      exact_mod_cast (show n + 1 ≤ hia + hib + n + 3 by omega)
    have hHn2 : ((n + 2 : ℕ) : ℤ) ≤ H := by
      rw [hHdef]
      exact_mod_cast (show n + 2 ≤ hia + hib + n + 3 by omega)
    have hAn1 : intExt a (-1) = 0 := by simp [intExt]
    have hAhi : ∀ i : ℤ, (hia : ℤ) < i → intExt a i = 0 := by
      intro i hi
      by_cases hi0 : 0 ≤ i
      · rw [intExt_of_nonneg hi0]
        have hgt : hia < i.toNat := by
          by_contra hc
          push Not at hc
          have h2 : ((i.toNat : ℕ) : ℤ) ≤ (hia : ℤ) := by exact_mod_cast hc
          rw [Int.toNat_of_nonneg hi0] at h2
          omega
        rw [ha.zero_out _ (Or.inr hgt)]
        simp
      · simp [intExt, hi0]
    have hAneg : ∀ x y : ℤ, x < y →
        intExt a x * intExt a (y + 1) - intExt a (x + 1) * intExt a y ≤ 0 := by
      intro x y hxy
      have hpf := pf2_int ha x (x + 1) y (y + 1) (by omega) (by omega) (by omega) (by ring)
      linarith [hpf]
    have hBnn : ∀ x y : ℤ, x < y →
        intExt b ((n : ℤ) + 1 - x) * intExt b ((n : ℤ) - y)
          ≤ intExt b ((n : ℤ) - x) * intExt b ((n : ℤ) + 1 - y) := by
      intro x y hxy
      rcases le_total ((n : ℤ) - x) ((n : ℤ) + 1 - y) with hle | hge
      · have hpf := pf2_int hb ((n : ℤ) - y) ((n : ℤ) - x) ((n : ℤ) + 1 - y) ((n : ℤ) + 1 - x)
          (by omega) hle (by omega) (by ring)
        rwa [mul_comm (intExt b ((n : ℤ) + 1 - x)) (intExt b ((n : ℤ) - y))]
      · have hpf := pf2_int hb ((n : ℤ) - y) ((n : ℤ) + 1 - y) ((n : ℤ) - x) ((n : ℤ) + 1 - x)
          (by omega) hge (by omega) (by ring)
        rwa [mul_comm (intExt b ((n : ℤ) + 1 - x)) (intExt b ((n : ℤ) - y)),
          mul_comm (intExt b ((n : ℤ) - x)) (intExt b ((n : ℤ) + 1 - y))]
    have hterm : ∀ i j : ℤ,
        (intExt a i * intExt a (j + 1) - intExt a (i + 1) * intExt a j)
          * (intExt b ((n : ℤ) - i) * intExt b ((n : ℤ) + 1 - j)
            - intExt b ((n : ℤ) + 1 - i) * intExt b ((n : ℤ) - j)) ≤ 0 := by
      intro i j
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact mul_nonpos_of_nonpos_of_nonneg (hAneg i j hlt) (sub_nonneg.mpr (hBnn i j hlt))
      · subst heq
        have hz : intExt a i * intExt a (i + 1) - intExt a (i + 1) * intExt a i = 0 := by ring
        rw [hz]
        simp
      · have hswap : (intExt a i * intExt a (j + 1) - intExt a (i + 1) * intExt a j)
              * (intExt b ((n : ℤ) - i) * intExt b ((n : ℤ) + 1 - j)
                - intExt b ((n : ℤ) + 1 - i) * intExt b ((n : ℤ) - j))
            = (intExt a j * intExt a (i + 1) - intExt a (j + 1) * intExt a i)
              * (intExt b ((n : ℤ) - j) * intExt b ((n : ℤ) + 1 - i)
                - intExt b ((n : ℤ) + 1 - j) * intExt b ((n : ℤ) - i)) := by ring
        rw [hswap]
        exact mul_nonpos_of_nonpos_of_nonneg (hAneg j i hgt) (sub_nonneg.mpr (hBnn j i hgt))
    have hshift1 : ∀ g : ℤ → ℤ,
        ∑ j ∈ Finset.Icc (-1) H, intExt a (j + 1) * g j
          = ∑ j ∈ Finset.Icc (-1) H, intExt a j * g (j - 1) :=
      fun g => sum_Icc_shift hH1 hAn1 hAhi
    have e1 : ∀ i : ℤ, intExt b (((n + 2 : ℕ) : ℤ) - i) = intExt b ((n : ℤ) + 2 - i) := by
      intro i
      congr 1
    have e2 : ∀ i : ℤ, intExt b (((n + 1 : ℕ) : ℤ) - i) = intExt b ((n : ℤ) + 1 - i) := by
      intro i
      congr 1
    have f1 : ∑ j ∈ Finset.Icc (-1) H, intExt a (j + 1) * intExt b ((n : ℤ) + 1 - j)
        = ∑ j ∈ Finset.Icc (-1) H, intExt a j * intExt b (((n + 2 : ℕ) : ℤ) - j) := by
      rw [hshift1]
      apply Finset.sum_congr rfl
      intro j _
      rw [e1 j]
      congr 2
      ring
    have f2 : ∑ j ∈ Finset.Icc (-1) H, intExt a (j + 1) * intExt b ((n : ℤ) - j)
        = ∑ j ∈ Finset.Icc (-1) H, intExt a j * intExt b (((n + 1 : ℕ) : ℤ) - j) := by
      rw [hshift1]
      apply Finset.sum_congr rfl
      intro j _
      rw [e2 j]
      congr 2
      ring
    have hT1 : ∑ i ∈ Finset.Icc (-1) H, ∑ j ∈ Finset.Icc (-1) H,
          intExt a i * intExt a (j + 1) * intExt b ((n : ℤ) - i) * intExt b ((n : ℤ) + 1 - j)
        = ((convSeq a b n : ℕ) : ℤ) * ((convSeq a b (n + 2) : ℕ) : ℤ) := by
      calc ∑ i ∈ Finset.Icc (-1) H, ∑ j ∈ Finset.Icc (-1) H,
              intExt a i * intExt a (j + 1) * intExt b ((n : ℤ) - i) * intExt b ((n : ℤ) + 1 - j)
          = (∑ i ∈ Finset.Icc (-1) H, intExt a i * intExt b ((n : ℤ) - i))
            * (∑ j ∈ Finset.Icc (-1) H, intExt a (j + 1) * intExt b ((n : ℤ) + 1 - j)) := by
            rw [Finset.sum_mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            ring
        _ = ((convSeq a b n : ℕ) : ℤ) * ((convSeq a b (n + 2) : ℕ) : ℤ) := by
            rw [← convSeq_int_eq_sum_Icc n hHn, f1, convSeq_int_eq_sum_Icc (n + 2) hHn2]
    have hT2 : ∑ i ∈ Finset.Icc (-1) H, ∑ j ∈ Finset.Icc (-1) H,
          intExt a i * intExt a (j + 1) * intExt b ((n : ℤ) + 1 - i) * intExt b ((n : ℤ) - j)
        = ((convSeq a b (n + 1) : ℕ) : ℤ) * ((convSeq a b (n + 1) : ℕ) : ℤ) := by
      calc ∑ i ∈ Finset.Icc (-1) H, ∑ j ∈ Finset.Icc (-1) H,
              intExt a i * intExt a (j + 1) * intExt b ((n : ℤ) + 1 - i) * intExt b ((n : ℤ) - j)
          = (∑ i ∈ Finset.Icc (-1) H, intExt a i * intExt b ((n : ℤ) + 1 - i))
            * (∑ j ∈ Finset.Icc (-1) H, intExt a (j + 1) * intExt b ((n : ℤ) - j)) := by
            rw [Finset.sum_mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            ring
        _ = ((convSeq a b (n + 1) : ℕ) : ℤ) * ((convSeq a b (n + 1) : ℕ) : ℤ) := by
            have g1 : (∑ i ∈ Finset.Icc (-1) H, intExt a i * intExt b ((n : ℤ) + 1 - i))
                = ∑ i ∈ Finset.Icc (-1) H, intExt a i * intExt b (((n + 1 : ℕ) : ℤ) - i) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [e2 i]
            rw [g1, f2, convSeq_int_eq_sum_Icc (n + 1) hHn1]
    have hT3 : ∑ i ∈ Finset.Icc (-1) H, ∑ j ∈ Finset.Icc (-1) H,
          intExt a (i + 1) * intExt a j * intExt b ((n : ℤ) - i) * intExt b ((n : ℤ) + 1 - j)
        = ((convSeq a b (n + 1) : ℕ) : ℤ) * ((convSeq a b (n + 1) : ℕ) : ℤ) := by
      calc ∑ i ∈ Finset.Icc (-1) H, ∑ j ∈ Finset.Icc (-1) H,
              intExt a (i + 1) * intExt a j * intExt b ((n : ℤ) - i) * intExt b ((n : ℤ) + 1 - j)
          = (∑ i ∈ Finset.Icc (-1) H, intExt a (i + 1) * intExt b ((n : ℤ) - i))
            * (∑ j ∈ Finset.Icc (-1) H, intExt a j * intExt b ((n : ℤ) + 1 - j)) := by
            rw [Finset.sum_mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            ring
        _ = ((convSeq a b (n + 1) : ℕ) : ℤ) * ((convSeq a b (n + 1) : ℕ) : ℤ) := by
            have g2 : (∑ j ∈ Finset.Icc (-1) H, intExt a j * intExt b ((n : ℤ) + 1 - j))
                = ∑ j ∈ Finset.Icc (-1) H, intExt a j * intExt b (((n + 1 : ℕ) : ℤ) - j) := by
              apply Finset.sum_congr rfl
              intro j _
              rw [e2 j]
            rw [f2, g2, convSeq_int_eq_sum_Icc (n + 1) hHn1]
    have hT4 : ∑ i ∈ Finset.Icc (-1) H, ∑ j ∈ Finset.Icc (-1) H,
          intExt a (i + 1) * intExt a j * intExt b ((n : ℤ) + 1 - i) * intExt b ((n : ℤ) - j)
        = ((convSeq a b (n + 2) : ℕ) : ℤ) * ((convSeq a b n : ℕ) : ℤ) := by
      calc ∑ i ∈ Finset.Icc (-1) H, ∑ j ∈ Finset.Icc (-1) H,
              intExt a (i + 1) * intExt a j * intExt b ((n : ℤ) + 1 - i) * intExt b ((n : ℤ) - j)
          = (∑ i ∈ Finset.Icc (-1) H, intExt a (i + 1) * intExt b ((n : ℤ) + 1 - i))
            * (∑ j ∈ Finset.Icc (-1) H, intExt a j * intExt b ((n : ℤ) - j)) := by
            rw [Finset.sum_mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            ring
        _ = ((convSeq a b (n + 2) : ℕ) : ℤ) * ((convSeq a b n : ℕ) : ℤ) := by
            rw [f1, convSeq_int_eq_sum_Icc (n + 2) hHn2, ← convSeq_int_eq_sum_Icc n hHn]
    have key : ∑ i ∈ Finset.Icc (-1) H, ∑ j ∈ Finset.Icc (-1) H,
          (intExt a i * intExt a (j + 1) - intExt a (i + 1) * intExt a j)
            * (intExt b ((n : ℤ) - i) * intExt b ((n : ℤ) + 1 - j)
              - intExt b ((n : ℤ) + 1 - i) * intExt b ((n : ℤ) - j))
        = 2 * (((convSeq a b n : ℕ) : ℤ) * ((convSeq a b (n + 2) : ℕ) : ℤ)
            - ((convSeq a b (n + 1) : ℕ) : ℤ) * ((convSeq a b (n + 1) : ℕ) : ℤ)) := by
      have hexpand : ∀ i j : ℤ,
          (intExt a i * intExt a (j + 1) - intExt a (i + 1) * intExt a j)
              * (intExt b ((n : ℤ) - i) * intExt b ((n : ℤ) + 1 - j)
                - intExt b ((n : ℤ) + 1 - i) * intExt b ((n : ℤ) - j))
          = intExt a i * intExt a (j + 1) * intExt b ((n : ℤ) - i) * intExt b ((n : ℤ) + 1 - j)
            - intExt a i * intExt a (j + 1) * intExt b ((n : ℤ) + 1 - i) * intExt b ((n : ℤ) - j)
            - intExt a (i + 1) * intExt a j * intExt b ((n : ℤ) - i) * intExt b ((n : ℤ) + 1 - j)
            + intExt a (i + 1) * intExt a j * intExt b ((n : ℤ) + 1 - i) * intExt b ((n : ℤ) - j) := by
        intro i j
        ring
      rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hexpand i j))]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hT1, hT2, hT3, hT4]
      ring
    have hsum_nonpos : ∑ i ∈ Finset.Icc (-1) H, ∑ j ∈ Finset.Icc (-1) H,
          (intExt a i * intExt a (j + 1) - intExt a (i + 1) * intExt a j)
            * (intExt b ((n : ℤ) - i) * intExt b ((n : ℤ) + 1 - j)
              - intExt b ((n : ℤ) + 1 - i) * intExt b ((n : ℤ) - j)) ≤ 0 :=
      by
        have h2 : (∑ i ∈ Finset.Icc (-1) H, ∑ j ∈ Finset.Icc (-1) H,
              (intExt a i * intExt a (j + 1) - intExt a (i + 1) * intExt a j)
                * (intExt b ((n : ℤ) - i) * intExt b ((n : ℤ) + 1 - j)
                  - intExt b ((n : ℤ) + 1 - i) * intExt b ((n : ℤ) - j)))
            ≤ ∑ i ∈ Finset.Icc (-1) H, ∑ j ∈ Finset.Icc (-1) H, (0 : ℤ) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
        simpa using h2
    have hleℤ : ((convSeq a b n * convSeq a b (n + 2) : ℕ) : ℤ)
        ≤ ((convSeq a b (n + 1) * convSeq a b (n + 1) : ℕ) : ℤ) := by
      push_cast
      linarith [key, hsum_nonpos]
    exact_mod_cast hleℤ

end DominationUnimodality

