module

public import DominationUnimodality.LowerGraphs
public import DominationUnimodality.PhaseWeights
public import DominationUnimodality.BlockWeights
public import DominationUnimodality.FiberSelections
public import DominationUnimodality.BundleCounts
public import DominationUnimodality.BundleParameters
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact counts of the independent block statuses in the concrete lower-bound graph. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {m a b q t : ℕ} {r : Fin m → ℕ}

/-- The vertices in a single block, with each vertex labeled by its bundle. -/
abbrev expanderBlock (a b q : ℕ) (r : Fin m → ℕ) : Fin m ⊕ Fin m → Type
  | .inl _ => Fin q × Fin a
  | .inr j => Fin (r j) × Fin b

instance (v : Fin m ⊕ Fin m) : Fintype (expanderBlock a b q r v) := by
  cases v
  · exact inferInstanceAs (Fintype (Fin q × Fin a))
  · rename_i j
    exact inferInstanceAs (Fintype (Fin (r j) × Fin b))

instance (v : Fin m ⊕ Fin m) : DecidableEq (expanderBlock a b q r v) := by
  cases v
  · exact inferInstanceAs (DecidableEq (Fin q × Fin a))
  · rename_i j
    exact inferInstanceAs (DecidableEq (Fin (r j) × Fin b))

/-- A selection of variable vertices, represented by its selection in each block. -/
def expanderBlockChoices :
    Finset (ExpanderVariables m a b q r) ≃ (∀ v, Finset (expanderBlock a b q r v)) :=
  Finset.sumEquiv.toEquiv.trans <|
    (Equiv.prodCongr
      ((Equiv.finsetCongr (Equiv.sigmaEquivProd _ _).symm).trans selectionEquiv)
      selectionEquiv).trans
      (Equiv.sumPiEquivProdPi (fun v => Finset (expanderBlock a b q r v))).symm

private theorem expanderBlockChoices_left_mem (s : Finset (ExpanderVariables m a b q r))
    (i : Fin m) (u : Fin q) (x : Fin a) :
    (u, x) ∈ (expanderBlockChoices s) (Sum.inl i) ↔ leftBundleVertex r i u x ∈ s := by
  change (u, x) ∈ selectionFiber (s.toLeft.map (Equiv.sigmaEquivProd _ _).symm.toEmbedding) i ↔ _
  rw [mem_selectionFiber, mem_map_equiv, mem_toLeft]
  rfl

private theorem expanderBlockChoices_right_mem (s : Finset (ExpanderVariables m a b q r))
    (j : Fin m) (u : Fin (r j)) (x : Fin b) :
    (u, x) ∈ (expanderBlockChoices s) (Sum.inr j) ↔ rightExpanderBundleVertex r j u x ∈ s := by
  change (u, x) ∈ selectionFiber s.toRight j ↔ _
  rw [mem_selectionFiber, mem_toRight]
  rfl

open Classical in
/-- The good choices in a block meet every bundle. -/
noncomputable def expanderGoodBlockChoices (a b q : ℕ) (r : Fin m → ℕ) (v : Fin m ⊕ Fin m) :
    Finset (Finset (expanderBlock a b q r v)) :=
  match v with
  | .inl _ => univ.filter fun s : Finset (Fin q × Fin a) => ∀ j : Fin q, ∃ x : Fin a, (j, x) ∈ s
  | .inr i => univ.filter fun s : Finset (Fin (r i) × Fin b) =>
      ∀ j : Fin (r i), ∃ x : Fin b, (j, x) ∈ s

theorem expanderGoodBlockChoices_nonempty (ha : 0 < a) (hb : 0 < b) (v : Fin m ⊕ Fin m) :
    (expanderGoodBlockChoices a b q r v).Nonempty := by
  refine ⟨univ, ?_⟩
  cases v
  · rw [expanderGoodBlockChoices, mem_filter]
    exact ⟨mem_univ _, fun _ => ⟨⟨0, ha⟩, mem_univ _⟩⟩
  · rw [expanderGoodBlockChoices, mem_filter]
    exact ⟨mem_univ _, fun _ => ⟨⟨0, hb⟩, mem_univ _⟩⟩

private theorem uniformBlockChoices_card (q s : ℕ) :
    ((univ : Finset (Finset (Fin q × Fin s))).filter
      (fun z => ∀ i : Fin q, ∃ x : Fin s, (i, x) ∈ z)).card = (2^s-1)^q := by
  classical
  let e := (Equiv.finsetCongr (Equiv.sigmaEquivProd (Fin q) (Fin s)).symm).trans
    (selectionEquiv (I := Fin q) (F := fun _ => Fin s))
  have mem (z : Finset (Fin q × Fin s)) (i : Fin q) (x : Fin s) :
      x ∈ (e z) i ↔ (i,x) ∈ z := by
    change x ∈ selectionFiber (z.map (Equiv.sigmaEquivProd _ _).symm.toEmbedding) i ↔ _
    rw [mem_selectionFiber, mem_map_equiv]
    rfl
  have same : ((univ : Finset (Finset (Fin q × Fin s))).filter
      (fun z => ∀ i : Fin q, ∃ x : Fin s, (i,x) ∈ z)).map e.toEmbedding =
      (allBundleSelections q s).filter (fun p => ∀ i, (p i).Nonempty) := by
    apply Finset.ext
    intro p
    rw [mem_map_equiv]
    simp only [mem_filter, mem_univ, true_and, mem_allBundleSelections, nonempty_def]
    simp only [← mem, Equiv.apply_symm_apply]
  rw [← card_map e.toEmbedding, same, card_good_bundle_block]

theorem expanderGoodBlockChoices_left_card (i : Fin m) :
    (expanderGoodBlockChoices a b q r (Sum.inl i)).card = (2^a-1)^q := by
  rw [expanderGoodBlockChoices]
  exact uniformBlockChoices_card q a

theorem expanderGoodBlockChoices_right_card (i : Fin m) :
    (expanderGoodBlockChoices a b q r (Sum.inr i)).card = (2^b-1)^(r i) := by
  rw [expanderGoodBlockChoices]
  exact uniformBlockChoices_card (r i) b

private theorem block_card_ratio (s q : ℕ) :
    ((2:ℝ)^(q*s)) / (((2^s-1)^q : ℕ) : ℝ) - 1 = (bundleHitMass s ^ q)⁻¹ - 1 := by
  have p := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (Nat.zero_le s)
  have one : 1 ≤ (2:ℕ)^s := by simp at p; exact p
  have b : bundleHitMass s = (((2 : ℕ)^s-1 : ℕ) : ℝ) / (2:ℝ)^s := by
    rw [bundleHitMass, one_div, inv_pow, Nat.cast_sub one, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
      sub_div, div_self (pow_ne_zero _ (by norm_num : (2:ℝ) ≠ 0)), one_div]
  rw [b, Nat.cast_pow, div_pow, inv_div, ← pow_mul, Nat.mul_comm s q]

/-- The local left-block count normalizes to the bad-to-good ratio in the paper. -/
theorem expanderBlockWeight_left (i : Fin m) :
    badBlockWeight (expanderGoodBlockChoices a b q r) (Sum.inl i) =
      (bundleHitMass a ^ q)⁻¹ - 1 := by
  unfold badBlockWeight
  rw [expanderGoodBlockChoices_left_card, Fintype.card_finset]
  have card : Fintype.card (expanderBlock a b q r (Sum.inl i)) = q*a := by
    change Fintype.card (Fin q × Fin a) = _
    simp [Fintype.card_prod]
  rw [card, Nat.cast_pow, Nat.cast_ofNat]
  exact block_card_ratio a q

/-- The right-hand ratio allows a separate rounded bundle count in every block. -/
theorem expanderBlockWeight_right (i : Fin m) :
    badBlockWeight (expanderGoodBlockChoices a b q r) (Sum.inr i) =
      (bundleHitMass b ^ r i)⁻¹ - 1 := by
  unfold badBlockWeight
  rw [expanderGoodBlockChoices_right_card, Fintype.card_finset]
  have card : Fintype.card (expanderBlock a b q r (Sum.inr i)) = r i*b := by
    change Fintype.card (Fin (r i) × Fin b) = _
    simp [Fintype.card_prod]
  rw [card, Nat.cast_pow, Nat.cast_ofNat]
  exact block_card_ratio b (r i)

/-- Bad block statuses computed from the choices coincide with those used
in the clause-hit criterion. -/
theorem expanderBlockStatus_eq (s : Finset (ExpanderVariables m a b q r)) :
    badBlockStatus (expanderGoodBlockChoices a b q r) (expanderBlockChoices s) =
      (leftBadBlocks s).disjSum (rightBadBlocks s) := by
  apply Finset.ext
  rintro (i | j)
  · rw [badBlockStatus, mem_filter, expanderGoodBlockChoices, mem_filter]
    simp [leftBadBlocks, not_forall, not_exists]
    constructor
    · rintro ⟨u, h⟩
      exact ⟨u, fun x hx => h x ((expanderBlockChoices_left_mem s i u x).mpr hx)⟩
    · rintro ⟨u, h⟩
      exact ⟨u, fun x hx => h x ((expanderBlockChoices_left_mem s i u x).mp hx)⟩
  · rw [badBlockStatus, mem_filter, expanderGoodBlockChoices, mem_filter]
    simp [rightBadBlocks, not_forall, not_exists]
    constructor
    · rintro ⟨u, h⟩
      exact ⟨u, fun x hx => h x ((expanderBlockChoices_right_mem s j u x).mpr hx)⟩
    · rintro ⟨u, h⟩
      exact ⟨u, fun x hx => h x ((expanderBlockChoices_right_mem s j u x).mp hx)⟩

/-- The size of a selection is the sum of the sizes selected in its blocks. -/
theorem expanderBlockChoices_card (s : Finset (ExpanderVariables m a b q r)) :
    s.card = ∑ v, (expanderBlockChoices s v).card := by
  rw [Fintype.sum_sum_type]
  have left := selectionFiber_card (s.toLeft.map (Equiv.sigmaEquivProd _ _).symm.toEmbedding)
  have right := selectionFiber_card s.toRight
  change s.card = (∑ i, (selectionFiber (s.toLeft.map (Equiv.sigmaEquivProd _ _).symm.toEmbedding) i).card) +
    ∑ j, (selectionFiber s.toRight j).card
  rw [← left, ← right, card_map, card_toLeft_add_card_toRight]

/-- For any collection of independent statuses, the normalized variable count
is exactly the sum of the products of local bad-to-good ratios. -/
theorem normalized_expanderBlockCount (E : Finset (Fin m × Fin m)) (Allowed : Finset (Fin m ⊕ Fin m) → Prop)
    [DecidablePred Allowed] (copies : 0 < t) (ha : 0 < a) (hb : 0 < b) :
    (((univ : Finset (Finset (ExpanderVariables m a b q r))).filter
      (fun s => satisfiesClauses (expanderNeighborhood (t:=t) (E:=E)) s ∧
        Allowed ((leftBadBlocks s).disjSum (rightBadBlocks s)))).card : ℝ) /
        goodBlockNormalizer (expanderGoodBlockChoices a b q r) =
      ∑ S ∈ univ.filter (fun S => independentStatus E S.toLeft S.toRight ∧ Allowed S),
        ∏ v ∈ S, badBlockWeight (expanderGoodBlockChoices a b q r) v := by
  let property (S : Finset (Fin m ⊕ Fin m)) :=
    independentStatus E S.toLeft S.toRight ∧ Allowed S
  let good := expanderGoodBlockChoices a b q r
  have same : ((univ : Finset (Finset (ExpanderVariables m a b q r))).filter
      (fun s => satisfiesClauses (expanderNeighborhood (t:=t) (E:=E)) s ∧
        Allowed ((leftBadBlocks s).disjSum (rightBadBlocks s)))).map expanderBlockChoices.toEmbedding =
      univ.filter (fun s => property (badBlockStatus good s)) := by
    ext s
    rw [mem_map_equiv]
    simp only [mem_filter, mem_univ, true_and, satisfies_expanderClauses_iff copies]
    have status := expanderBlockStatus_eq (expanderBlockChoices.symm s)
    rw [Equiv.apply_symm_apply] at status
    simp only [property, good, status, toLeft_disjSum, toRight_disjSum]
  rw [← card_map expanderBlockChoices.toEmbedding, same]
  exact normalized_block_total good property (expanderGoodBlockChoices_nonempty ha hb)

end DominationUnimodality
