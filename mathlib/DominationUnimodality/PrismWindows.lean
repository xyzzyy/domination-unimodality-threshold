module

public import DominationUnimodality.IndependentExtension
public import DominationUnimodality.Prism
import Mathlib.Tactic.Linarith

/-! Two separated size windows produce three peaks in the square. -/

@[expose] public section

namespace DominationUnimodality

open Finset

/-- Two ordered strict valleys, with a shared intervening peak. -/
def TwoValleysThrough (a : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ i j k l m, i < j ∧ j < k ∧ k < l ∧ l < m ∧ m ≤ n ∧
    a j < min (a i) (a k) ∧ a l < min (a k) (a m)

theorem TwoValleysThrough.nonunimodal {a : ℕ → ℕ} {n : ℕ} (h : TwoValleysThrough a n) :
    ¬ UnimodalThrough a n := by
  obtain ⟨i, j, k, l, m, ij, jk, kl, lm, mn, low, _⟩ := h
  exact not_unimodalThrough_of_strictValley ij jk (by omega : k ≤ n) low

private theorem interval_peaks (a : ℕ → ℕ) (x y z w n : ℕ)
    (xy : x + 2*w + 1 < y) (yz : y + 2*w + 1 < z)
    (bound : ∀ k, 0 < a k → k ≤ n)
    (mass : ∀ p ∈ ({x,y,z} : Finset ℕ), ∀ q ∈ ({x+w+1,y+w+1} : Finset ℕ),
      (∑ k ∈ Icc q (q+w), a k) < ∑ k ∈ Icc p (p+w), a k) : TwoValleysThrough a n := by
  have ne (u : ℕ) : (Icc u (u+w)).Nonempty := ⟨u, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have compare (p q i j : ℕ) (hp : p ∈ ({x,y,z} : Finset ℕ))
      (hq : q ∈ ({x+w+1,y+w+1} : Finset ℕ))
      (hi : ∀ k ∈ Icc p (p+w), a k ≤ a i) (hj : ∀ k ∈ Icc q (q+w), a j ≤ a k) :
      a j < a i := by
    by_contra! h
    have ca : (Icc p (p+w)).card = (Icc q (q+w)).card := by simp [Nat.card_Icc]; omega
    apply (not_le_of_gt (mass p hp q hq))
    calc
      _ ≤ ∑ _k ∈ Icc p (p+w), a i := sum_le_sum hi
      _ = ∑ _k ∈ Icc q (q+w), a i := by simp only [sum_const, ca]
      _ ≤ _ := sum_le_sum fun k hk => h.trans (hj k hk)
  obtain ⟨i, hi, pi⟩ := exists_max_image _ a (ne x)
  obtain ⟨j, hj, pj⟩ := exists_min_image _ a (ne (x+w+1))
  obtain ⟨k, hk, pk⟩ := exists_max_image _ a (ne y)
  obtain ⟨l, hl, pl⟩ := exists_min_image _ a (ne (y+w+1))
  obtain ⟨m, hm, pm⟩ := exists_max_image _ a (ne z)
  simp only [mem_Icc] at hi hj hk hl hm
  have hlast := compare z (y+w+1) m l (by simp) (by simp) pm pl
  exact ⟨i,j,k,l,m, by omega, by omega, by omega, by omega, bound m (by omega),
    lt_min (compare x (x+w+1) i j (by simp) (by simp) pi pj)
      (compare y (x+w+1) k j (by simp) (by simp) pk pj),
    lt_min (compare y (y+w+1) k l (by simp) (by simp) pk pl) hlast⟩

/-- If two short separated intervals each contain at least 45 percent of
the choices, their self-convolution has two strict valleys. -/
theorem twoValleys_of_pair_counts {Ω : Type*} (S : Finset Ω) (size : Ω → ℕ)
    (x y w n : ℕ) (sep : x + 4*w + 1 < y) (present : S.Nonempty)
    (cap : ∀ u ∈ S, size u ≤ n)
    (low : 9*S.card ≤ 20*(S.filter fun u => size u ∈ Icc x (x+w)).card)
    (high : 9*S.card ≤ 20*(S.filter fun u => size u ∈ Icc y (y+w)).card) :
    let a (k : ℕ) := ((S ×ˢ S).filter fun u => size u.1 + size u.2 = k).card
    TwoValleysThrough a (2*n) := by
  classical
  let L := S.filter fun u => size u ∈ Icc x (x+w)
  let H := S.filter fun u => size u ∈ Icc y (y+w)
  let U := L ∪ H
  let f (u : Ω × Ω) := size u.1 + size u.2
  let W (z : ℕ) := (S ×ˢ S).filter fun u => f u ∈ Icc z (z+2*w)
  have dl : Disjoint L H := by
    apply disjoint_left.mpr
    intro u hu hv
    simp only [L, H, mem_filter, mem_Icc] at hu hv
    omega
  have sub : U ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have count : 9*S.card ≤ 10*U.card := by
    change 9*S.card ≤ 20*L.card at low
    change 9*S.card ≤ 20*H.card at high
    rw [show U = L ∪ H from rfl, card_union_of_disjoint dl]
    omega
  have prod (p q : ℕ) (hp : p ∈ ({x,y} : Finset ℕ)) (hq : q ∈ ({x,y} : Finset ℕ)) :
      81*S.card^2 ≤ 400*(W (p+q)).card := by
    let A (r : ℕ) := S.filter fun u => size u ∈ Icc r (r+w)
    have h (r : ℕ) (hr : r ∈ ({x,y} : Finset ℕ)) : 9*S.card ≤ 20*(A r).card := by
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl|rfl
      · exact low
      · exact high
    have hsub : A p ×ˢ A q ⊆ W (p+q) := by
      rintro ⟨u,v⟩ huv
      simp only [A, W, f, mem_product, mem_filter, mem_Icc] at huv ⊢
      exact ⟨⟨huv.1.1, huv.2.1⟩, by omega, by omega⟩
    have card := card_le_card hsub
    rw [card_product] at card
    nlinarith only [Nat.mul_le_mul (h p hp) (h q hq), card]
  have middle (q : ℕ) (hq : q ∈ ({x+x+2*w+1,x+y+2*w+1} : Finset ℕ)) :
      100*(W q).card ≤ 19*S.card^2 := by
    have dis : Disjoint (U ×ˢ U) (W q) := by
      apply disjoint_left.mpr
      rintro ⟨u,v⟩ huv bad
      simp only [U, L, H, W, f, mem_product, mem_union, mem_filter, mem_Icc,
        mem_insert, mem_singleton] at huv bad hq
      omega
    have subset : (U ×ˢ U) ∪ W q ⊆ S ×ˢ S :=
      union_subset (product_subset_product sub sub) (filter_subset _ _)
    have total := card_le_card subset
    rw [card_union_of_disjoint dis, card_product, card_product] at total
    nlinarith only [total, Nat.mul_le_mul count count]
  apply interval_peaks _ (x+x) (x+y) (y+y) (2*w) _ (by omega) (by omega)
  · intro k pos
    obtain ⟨⟨u,v⟩, h⟩ := card_pos.mp pos
    rw [mem_filter, mem_product] at h
    have h1 := cap u h.1.1
    have h2 := cap v h.1.2
    dsimp only at h
    omega
  · intro p hp q hq
    have peak : 81*S.card^2 ≤ 400*(W p).card := by
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl|rfl|rfl
      · exact prod x x (by simp) (by simp)
      · exact prod x y (by simp) (by simp)
      · exact prod y y (by simp) (by simp)
    rw [sum_count_by_size (S ×ˢ S) f, sum_count_by_size (S ×ˢ S) f]
    change (W q).card < (W p).card
    have pos := pow_pos (card_pos.mpr present) 2
    nlinarith only [pos, peak, middle q hq]

/-- The two valleys transfer to total domination on the prism. -/
theorem prism_twoValleys {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (color : V → Bool)
    (proper : ∀ v w, G.Adj v w → color v ≠ color w) (x y w : ℕ)
    (sep : x + 4*w + 1 < y)
    (low : let S := univ.filter (hits (neighborhoodFamily G true))
           9*S.card ≤ 20*(S.filter fun u => u.card ∈ Icc x (x+w)).card)
    (high : let S := univ.filter (hits (neighborhoodFamily G true))
            9*S.card ≤ 20*(S.filter fun u => u.card ∈ Icc y (y+w)).card) :
    TwoValleysThrough (dominationPolynomial (prismGraph G) false).coeff
      (Fintype.card (Bool × V)) := by
  let S := univ.filter (hits (neighborhoodFamily G true))
  have present : S.Nonempty := by
    refine ⟨univ, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rw [hits_neighborhoodFamily_iff]
    exact fun v => ⟨v, mem_univ _, Or.inr ⟨rfl, rfl⟩⟩
  rw [totalDominationPolynomial_prism G color proper, pow_two, Fintype.card_prod,
    Fintype.card_bool]
  unfold dominationPolynomial
  rw [funext (rankPolynomial_product_coeff_count _ _)]
  exact twoValleys_of_pair_counts S Finset.card x y w _ sep present
    (fun u _ => card_le_univ u) low high

end DominationUnimodality
