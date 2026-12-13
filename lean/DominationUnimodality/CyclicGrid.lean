module

public import DominationUnimodality.FourierCertificate
public import DominationUnimodality.CyclicOrdinaryTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The four cyclic families as instances of the truncated grid bound. -/

@[expose] public section

namespace DominationUnimodality

open Finset Polynomial
set_option synthInstance.maxSize 1024

/-- The polynomial P is evaluated on the grid. The desired polynomial Q
can lose at most E selections at each rank through anchor corrections. -/
structure GridModel (Q P : ℕ[X]) (N t : ℕ) (err E : ℝ) : Prop where
  tail : GridTail P N t err
  upper : ∀ k, Q.coeff k ≤ P.coeff k
  lower : ∀ k, (P.coeff k : ℝ) ≤ Q.coeff k + E

variable {N t : ℕ} {err E : ℝ} {P Q : ℕ[X]}

theorem GridModel.nonunimodal (h : GridModel Q P N t err E) (hn : 0 < N)
    {i j k n : ℕ} (ij : i < j) (jk : j < k) (kn : k ≤ n)
    {r s : ℝ} (hr : 1 ≤ r) (hs : 0 < s) (hs' : s ≤ 1)
    (left : gridAverage P N t j + err + E <
      gridAverage P N t i - err - aliasBound P N i r s)
    (right : gridAverage P N t j + err + E <
      gridAverage P N t k - err - aliasBound P N k r s) :
    ¬ UnimodalThrough Q.coeff n :=
  not_unimodalThrough_of_strictValley ij jk kn (lt_min
    (h.tail.compare hn hr hs hs' (h.lower i) (h.upper j) left)
    (h.tail.compare hn hr hs hs' (h.lower k) (h.upper j) right))

theorem GridTail.model (tail : GridTail P N t err) : GridModel P P N t err 0 :=
  ⟨tail, fun _ => le_rfl, fun _ => by simp⟩

noncomputable def gridMass (P : ℕ[X]) : ℝ := Nat.cast (P.eval 1)

theorem gridModel_total_split (n p q b : ℕ) (blocks : 2 ≤ n + 1)
    (hp : 0 < p) (hq : 0 < q) (hn : 0 < N) (ht : 2 * t ≤ N) :
    let C := 2*(n+1)*p*q
    let A := Matrix.trace (cyclicTotalMatrix p q b ^ (n+1)) * (1+X)^C
    GridModel (dominationPolynomial (cyclicSplitGraph (n+1) p q b) false) A N t
      (gridMass A * gridDecay N t ^ C) 0 := by
  rw [totalDominationPolynomial_cyclicSplit n p q b blocks hp hq]
  exact (gridTail_free _ _ hn ht).model

theorem gridModel_total_bipartite (n p q b : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hn : 0 < N) (ht : 2 * t ≤ N) :
    let C := 2*(n+1)*p*q
    let A := Matrix.trace (cyclicTotalMatrix p q b ^ (n+1)) * (1+X)^(C+1) *
      rankPolynomial (fun s : Finset (Fin (b+1)) => s.Nonempty)
    GridModel (dominationPolynomial (cyclicBipartiteGraph (n+1) p q b) false) A N t
      (gridMass A * gridDecay N t ^ C) 0 := by
  rw [totalDominationPolynomial_cyclicBipartite n p q b hp hq]
  dsimp only
  rw [show ∀ (L R : ℕ[X]) (c : ℕ), L * (1+X)^(c+1) * R =
    (L * (1+X) * R) * (1+X)^c by intros; rw [pow_succ]; ring]
  exact (gridTail_free _ _ hn ht).model

noncomputable def ordinaryGridError (P : ℕ[X]) (m p q b N t : ℕ) : ℝ :=
  gridMass P * gridDecay N t ^ (m*p*q) + (2 : ℝ)^(m*(p+b*q)) * 2^(m*p*q)

theorem gridModel_ordinary_split (n p q b : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hn : 0 < N) (ht : 2 * t ≤ N) :
    let A := Matrix.trace (cyclicOrdinaryMatrix p q b ^ (n+1))
    GridModel (dominationPolynomial (cyclicSplitGraph (n+1) p q b) true) A N t
      (ordinaryGridError A (n+1) p q b N t) 0 := by
  dsimp only
  rw [← ordinaryDominationPolynomial_cyclicSplit n p q b hp hq]
  apply GridTail.model
  let G := splitClauseGraph (cyclicNeighborhood (m:=n+1) (p:=p) (q:=q) (b:=b))
  change GridTail (dominationPolynomial G true) N t
    (ordinaryGridError (dominationPolynomial G true) (n+1) p q b N t)
  dsimp only [G]
  rw [ordinaryDominationPolynomial_splitClauseGraph _ (cyclicNeighborhood_covers hp hq)]
  let V := CyclicVariable (n+1) p q b
  let f (s : Finset V) := (forcedClauses cyclicNeighborhood s).card
  have card : ((univ : Finset (Finset V)).card : ℝ) = (2 : ℝ)^((n+1)*(p+b*q)) := by
    have cv : Fintype.card V = (n+1)*(p+b*q) := by
      simp [V, CyclicVariable, Fintype.card_sum, Fintype.card_prod]
      ring
    rw [card_univ, Fintype.card_finset, cv, Nat.cast_pow, Nat.cast_ofNat]
  unfold ordinaryGridError
  rw [← card]
  exact gridTail_forced univ (fun s : Finset V => s.card + f s)
    (fun s => Fintype.card (CyclicClause (n+1) p q) - f s) _ hn ht

/-- A single bound includes all discarded proper anchor choices and
all uncovered variables. This is valid even at ranks above the clause count. -/
noncomputable def ordinaryGridLoss (P : ℕ[X]) (m p q b : ℕ) : ℝ :=
  (2 : ℝ)^(b+1) + (m*(p+b*q) : ℕ) * gridMass P / (2 : ℝ)^(2*min p q)

theorem gridModel_ordinary_bipartite (n p q b : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hn : 0 < N) (ht : 2 * t ≤ N) :
    let A := Matrix.trace (cyclicOrdinaryMatrix p q b ^ (n+1))
    let K : ℕ[X] := (1+X) * rankPolynomial (fun s : Finset (Fin (b+1)) => s.Nonempty) + X
    GridModel (dominationPolynomial (cyclicBipartiteGraph (n+1) p q b) true)
      (A * K) N t (ordinaryGridError A (n+1) p q b N t * gridMass K)
      (ordinaryGridLoss A (n+1) p q b) := by
  dsimp only
  rw [← ordinaryDominationPolynomial_cyclicSplit n p q b hp hq]
  let D := dominationPolynomial (cyclicSplitGraph (n+1) p q b) true
  let A := rankPolynomial (fun s : Finset (Fin (b+1)) => s.Nonempty)
  let K : ℕ[X] := (1+X) * A + X
  let B := dominationPolynomial (cyclicBipartiteGraph (n+1) p q b) true
  let F := cyclicNeighborhood (m:=n+1) (p:=p) (q:=q) (b:=b)
  let U := ordinarySplitUncoveredPolynomial F * X
  let L := X^(2*(n+1)*p*q) *
    rankPolynomial (fun s : Finset (Fin (b+1)) => s.Nonempty ∧ s ≠ univ)
  have eqn (k : ℕ) : (D*K).coeff k = B.coeff k + L.coeff k + U.coeff k := by
    have h : B + L + U = D * K :=
      ordinaryDominationPolynomial_cyclicBipartiteWithUncovered n p q b hp hq
    rw [← h, coeff_add, coeff_add]
  have split := gridModel_ordinary_split n p q b hp hq hn ht
  dsimp only at split
  rw [← ordinaryDominationPolynomial_cyclicSplit n p q b hp hq] at split
  refine ⟨split.tail.mul hn K, fun k => ?_, fun k => ?_⟩
  · change B.coeff k ≤ (D*K).coeff k
    rw [eqn]
    omega
  · have discard : L.coeff k ≤ 2^(b+1) := by
      have h := coeff_mul_binomial_le L 0 k
      simp only [pow_zero, mul_one, Nat.zero_div, Nat.choose_zero_right] at h
      have hev := congrArg (Polynomial.eval 1) (rankPolynomial_anchor_proper_add (A:=Fin (b+1)))
      simp only [eval_add, eval_one, eval_pow, eval_X, Fintype.card_fin, one_pow,
        show (1:ℕ)+1 = 2 from rfl] at hev
      refine h.trans ?_
      simp only [L, eval_mul, eval_pow, eval_X, one_pow, one_mul]
      omega
    have miss := coeff_ordinarySplitUncovered_le F (2*min p q) k cyclicIncidentClauses_card_ge
    have cv : Fintype.card (CyclicVariable (n+1) p q b) = (n+1)*(p+b*q) := by
      simp [CyclicVariable, Fintype.card_sum, Fintype.card_prod]
      ring
    rw [cv] at miss
    have miss' : (U.coeff k : ℝ) ≤ ((n+1)*(p+b*q) : ℕ) * gridMass D / (2:ℝ)^(2*min p q) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      unfold gridMass
      exact_mod_cast miss
    have discard' : (L.coeff k : ℝ) ≤ (2:ℝ)^(b+1) := by exact_mod_cast discard
    rw [eqn, Nat.cast_add, Nat.cast_add, add_assoc]
    exact add_le_add le_rfl (add_le_add discard' miss')

end DominationUnimodality
