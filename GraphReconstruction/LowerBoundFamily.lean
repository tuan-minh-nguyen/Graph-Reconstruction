module

public import GraphReconstruction.Switching
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# The incidence of the four switched vertices

In Section 3.1 the six right vertices correspond to the six edges of the
complete graph on four vertices. We give this incidence explicitly and
derive the finite colour-word comparison using the existing switching theorem.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace GraphReconstruction

/-- The plus incidence: the rows are the four types and the columns are
12, 13, 14, 23, 24, 34 in this order. -/
def plusIncidenceNat (i : Fin 4) (j : Fin 6) : ℕ :=
  if (i = 0 ∧ (j = 0 ∨ j = 1 ∨ j = 2)) ∨
     (i = 1 ∧ (j = 0 ∨ j = 3 ∨ j = 4)) ∨
     (i = 2 ∧ (j = 1 ∨ j = 3 ∨ j = 5)) ∨
     (i = 3 ∧ (j = 2 ∨ j = 4 ∨ j = 5)) then 1 else 0

theorem plusIncidenceNat_row_sum (i : Fin 4) :
    ∑ j : Fin 6, plusIncidenceNat i j = 3 := by
  revert i
  decide

theorem plusIncidenceNat_col_sum (j : Fin 6) :
    ∑ i : Fin 4, plusIncidenceNat i j = 2 := by
  revert j
  decide

theorem plusIncidenceNat_le_one (i : Fin 4) (j : Fin 6) :
    plusIncidenceNat i j ≤ 1 := by
  unfold plusIncidenceNat
  split <;> omega

/-- The six right vertices, with any additional left vertices indexed by W.
No switched vertex is adjacent to a vertex of W. -/
def plusIncidence (W : Type*) : Matrix (Fin 4) (Fin 6 ⊕ W) ℝ :=
  Matrix.of fun i j => match j with
    | Sum.inl j => plusIncidenceNat i j
    | Sum.inr _ => 0

theorem plusIncidence_row_sum (W : Type*) [Fintype W] (i : Fin 4) :
    ∑ j : Fin 6 ⊕ W, plusIncidence W i j = 3 := by
  rw [Fintype.sum_sum_type]
  change (∑ j : Fin 6, (plusIncidenceNat i j : ℝ)) + (∑ _j : W, (0 : ℝ)) = 3
  rw [Finset.sum_const_zero, add_zero, ← Nat.cast_sum, plusIncidenceNat_row_sum]
  norm_num

theorem plusIncidence_col_sum (W : Type*) (j : Fin 6 ⊕ W) :
    (∀ i, plusIncidence W i j = 0) ∨ ∑ i : Fin 4, plusIncidence W i j = 2 := by
  cases j with
  | inl j =>
    right
    change ∑ i : Fin 4, (plusIncidenceNat i j : ℝ) = 2
    rw [← Nat.cast_sum, plusIncidenceNat_col_sum]
    norm_num
  | inr j => exact Or.inl (fun _ => rfl)

/-- For this explicit incidence, switching a monochromatic plus set preserves
the probability of each initial word from any vertex outside the set. The
matrix A₀ is the unchanged adjacency on the other vertices. -/
theorem colourWordProbability_eq_of_explicit_plus_switch
    {W C : Type*} [Fintype W] [DecidableEq W] [DecidableEq C]
    (ξ : Fin 4 ⊕ (Fin 6 ⊕ W) → C) (c : C)
    (hξ : ∀ i : Fin 4, ξ (Sum.inl i) = c)
    (A₀ : Matrix (Fin 6 ⊕ W) (Fin 6 ⊕ W) ℝ)
    (root : Fin 6 ⊕ W) (a : C) (as : List C) :
    colourWordProbability ξ
      (rowNormalizedAdjacency (Matrix.fromBlocks 0
        (switchedIncidence (plusIncidence W)) (switchedIncidence (plusIncidence W))ᵀ A₀))
      (Sum.inr root) a as =
    colourWordProbability ξ
      (rowNormalizedAdjacency (Matrix.fromBlocks 0 (plusIncidence W) (plusIncidence W)ᵀ A₀))
      (Sum.inr root) a as := by
  exact colourWordProbability_eq_of_monochromaticSwitch ξ c hξ
    (plusIncidence W) A₀ (plusIncidence_col_sum W) 3
    (plusIncidence_row_sum W) root a as


section ExplicitFamily

/-- The plus and minus vertices of type i in the graph G_t of Section 3.1. -/
abbrev FamilyLeft (k : Fin 4 → ℕ) (t : ℕ) :=
  (Σ i : Fin 4, Fin (k i - t)) ⊕ (Fin 4 × Fin t)

/-- The six right vertices followed by all the left vertices of G_t. -/
abbrev FamilyVertex (k : Fin 4 → ℕ) (t : ℕ) :=
  Fin 6 ⊕ FamilyLeft k t

/-- A plus vertex is adjacent to the three right vertices of its type;
a minus vertex is adjacent to the complementary three right vertices. -/
def familyIncidence {k : Fin 4 → ℕ} {t : ℕ}
    (x : FamilyLeft k t) (j : Fin 6) : Prop :=
  match x with
  | Sum.inl p => plusIncidenceNat p.1 j = 1
  | Sum.inr p => plusIncidenceNat p.1 j = 0

/-- The explicit bipartite graph family in Section 3.1, before transport
to a vertex set of the form Fin n. -/
def lowerBoundGraph (k : Fin 4 → ℕ) (t : ℕ) : SimpleGraph (FamilyVertex k t) where
  Adj u v := match u, v with
    | Sum.inl j, Sum.inr x => familyIncidence x j
    | Sum.inr x, Sum.inl j => familyIncidence x j
    | _, _ => False
  symm := ⟨by
    intro u v
    cases u <;> cases v <;> exact id⟩
  loopless := ⟨by
    intro u
    cases u <;> exact id⟩

/-- Each plus type shares a right neighbour with plus type 0. -/
theorem plus_types_share_right : ∀ i : Fin 4, ∃ j : Fin 6,
    plusIncidenceNat 0 j = 1 ∧ plusIncidenceNat i j = 1 := by
  decide

/-- Every right vertex has a plus neighbour whenever every plus type is present. -/
theorem right_has_plus_type : ∀ j : Fin 6, ∃ i : Fin 4,
    plusIncidenceNat i j = 1 := by
  decide

/-- Every minus type has a right neighbour. -/
theorem minus_type_has_right : ∀ i : Fin 4, ∃ j : Fin 6,
    plusIncidenceNat i j = 0 := by
  decide

/-- The explicit family is connected when each plus type has a vertex.
There is no positivity requirement on the number of minus vertices. -/
theorem lowerBoundGraph_connected (k : Fin 4 → ℕ) (t : ℕ)
    (hplus : ∀ i, 0 < k i - t) : (lowerBoundGraph k t).Connected := by
  let p : Fin 4 → FamilyVertex k t :=
    fun i => Sum.inr (Sum.inl ⟨i, ⟨0, hplus i⟩⟩)
  let G := lowerBoundGraph k t
  have plusReach (i : Fin 4) (v : Fin (k i - t)) :
      G.Reachable (p 0) (Sum.inr (Sum.inl ⟨i, v⟩)) := by
    obtain ⟨j, h0, hi⟩ := plus_types_share_right i
    have h₁ : G.Adj (p 0) (Sum.inl j) := h0
    have h₂ : G.Adj (Sum.inl j) (Sum.inr (Sum.inl ⟨i, v⟩)) := hi
    exact h₁.reachable.trans h₂.reachable
  have rightReach (j : Fin 6) : G.Reachable (p 0) (Sum.inl j) := by
    obtain ⟨i, hi⟩ := right_has_plus_type j
    have ha : G.Adj (p i) (Sum.inl j) := hi
    exact (plusReach i ⟨0, hplus i⟩).trans ha.reachable
  apply SimpleGraph.connected_iff_exists_forall_reachable.mpr
  refine ⟨p 0, ?_⟩
  intro v
  rcases v with j | (x | x)
  · exact rightReach j
  · exact plusReach x.1 x.2
  · obtain ⟨j, hj⟩ := minus_type_has_right x.1
    have ha : G.Adj (Sum.inl j) (Sum.inr (Sum.inr x)) := hj
    exact (rightReach j).trans ha.reachable


/-- The family has n vertices when the sum of the four type sizes is n-6,
independently of the switching parameter. -/
theorem lowerBoundGraph_card (k : Fin 4 → ℕ) (t : ℕ)
    (h : ∀ i, t ≤ k i) :
    Fintype.card (FamilyVertex k t) = 6 + ∑ i, k i := by
  classical
  simp only [FamilyVertex, FamilyLeft, Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_fin, Fintype.card_prod]
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  omega

/-- The number of neighbours of any vertex, expressed as a finite sum of
adjacency indicators. -/
noncomputable def familyDegree (k : Fin 4 → ℕ) (t : ℕ) (v : FamilyVertex k t) : ℕ := by
  classical
  exact ∑ w : FamilyVertex k t, if (lowerBoundGraph k t).Adj v w then 1 else 0

private theorem plusIncidenceNat_eq_one_iff (i : Fin 4) (j : Fin 6) :
    (if plusIncidenceNat i j = 1 then (1 : ℕ) else 0) = plusIncidenceNat i j := by
  have h := plusIncidenceNat_le_one i j
  split_ifs <;> omega

private theorem plusIncidenceNat_eq_zero_iff (i : Fin 4) (j : Fin 6) :
    (if plusIncidenceNat i j = 0 then (1 : ℕ) else 0) = 1 - plusIncidenceNat i j := by
  have h := plusIncidenceNat_le_one i j
  split_ifs <;> omega

theorem minusIncidenceNat_row_sum (i : Fin 4) :
    ∑ j : Fin 6, (1 - plusIncidenceNat i j) = 3 := by
  revert i
  decide

theorem minusIncidenceNat_col_sum (j : Fin 6) :
    ∑ i : Fin 4, (1 - plusIncidenceNat i j) = 2 := by
  revert j
  decide

/-- Every left vertex has degree three. -/
theorem familyDegree_left (k : Fin 4 → ℕ) (t : ℕ) (x : FamilyLeft k t) :
    familyDegree k t (Sum.inr x) = 3 := by
  classical
  unfold familyDegree
  rw [Fintype.sum_sum_type]
  cases x with
  | inl p =>
    simp only [lowerBoundGraph, familyIncidence, if_false, Finset.sum_const_zero, add_zero,
      plusIncidenceNat_eq_one_iff]
    exact plusIncidenceNat_row_sum p.1
  | inr p =>
    simp only [lowerBoundGraph, familyIncidence, if_false, Finset.sum_const_zero, add_zero,
      plusIncidenceNat_eq_zero_iff]
    exact minusIncidenceNat_row_sum p.1

/-- Each right vertex has degree equal to the sum of the corresponding two
type sizes, independent of t. We express the two types by their plus incidences. -/
theorem familyDegree_right (k : Fin 4 → ℕ) (t : ℕ) (j : Fin 6)
    (h : ∀ i, t ≤ k i) :
    familyDegree k t (Sum.inl j) = ∑ i : Fin 4, k i * plusIncidenceNat i j := by
  classical
  unfold familyDegree
  rw [Fintype.sum_sum_type]
  simp only [lowerBoundGraph, if_false, Finset.sum_const_zero, zero_add]
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type]
  simp only [familyIncidence, plusIncidenceNat_eq_one_iff, plusIncidenceNat_eq_zero_iff,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.sum_add_distrib]
  have hsum : ∑ i : Fin 4, t * (1 - plusIncidenceNat i j) =
      ∑ i : Fin 4, t * plusIncidenceNat i j := by
    simp only [← Finset.mul_sum, minusIncidenceNat_col_sum, plusIncidenceNat_col_sum]
  rw [Finset.sum_add_distrib, hsum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_mul, Nat.sub_add_cancel (h i)]

/-- All six right degrees exceed three when every type size is at least two. -/
theorem familyDegree_right_gt_three (k : Fin 4 → ℕ) (t : ℕ) (j : Fin 6)
    (h : ∀ i, t ≤ k i) (hk : ∀ i, 2 ≤ k i) :
    3 < familyDegree k t (Sum.inl j) := by
  rw [familyDegree_right k t j h]
  have hb : ∑ i : Fin 4, 2 * plusIncidenceNat i j ≤
      ∑ i : Fin 4, k i * plusIncidenceNat i j := by
    exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (hk i))
  rw [← Finset.mul_sum, plusIncidenceNat_col_sum] at hb
  omega

end ExplicitFamily

end GraphReconstruction
