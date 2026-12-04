module

public import GraphReconstruction.Switching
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

end GraphReconstruction
