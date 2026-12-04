module

public import GraphReconstruction.ReconstructionAlgebra
import Mathlib.Tactic

/-!
# Recovery inside colour classes of size at most three

These lemmas implement the weighted intersection tests and the degree
recovery arguments in Steps 2, 3 and 5 of Proposition 2.2.
-/

@[expose] public section

open scoped BigOperators

namespace GraphReconstruction

section WeightedIntersections

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The weighted sum over the intersection of two sets. -/
noncomputable def weightedIntersection (w : V → ℝ) (s t : Finset V) : ℝ :=
  ∑ v : V, if v ∈ s ∧ v ∈ t then w v else 0

/-- Positive weights detect whether the two sets are disjoint. -/
theorem weightedIntersection_eq_zero_iff {w : V → ℝ} (hw : ∀ v, 0 < w v)
    (s t : Finset V) : weightedIntersection w s t = 0 ↔ Disjoint s t := by
  classical
  unfold weightedIntersection
  constructor
  · intro h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun v (_ : v ∈ (Finset.univ : Finset V)) => by
        split_ifs <;> first | exact (hw v).le | exact le_rfl)).mp h
    apply Finset.disjoint_left.mpr
    intro v hs ht
    have hzero := hz v (Finset.mem_univ v)
    simp only [if_pos (show v ∈ s ∧ v ∈ t from ⟨hs, ht⟩)] at hzero
    exact (ne_of_gt (hw v)) hzero
  · intro h
    apply Finset.sum_eq_zero
    intro v _
    exact if_neg (fun hv => Finset.disjoint_left.mp h hv.1 hv.2)

/-- The difference of the two diagonal entries and twice the intersection
entry is the weighted sum over the symmetric difference. -/
theorem weightedIntersection_difference (w : V → ℝ) (s t : Finset V) :
    weightedIntersection w s s + weightedIntersection w t t -
      2 * weightedIntersection w s t =
      ∑ v : V, if (v ∈ s ∧ v ∉ t) ∨ (v ∉ s ∧ v ∈ t) then w v else 0 := by
  classical
  unfold weightedIntersection
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hs : v ∈ s <;> by_cases ht : v ∈ t <;>
    simp [hs, ht] <;> ring

/-- Equality of two sets is detected by their weighted intersection entries. -/
theorem weightedIntersection_eq_iff {w : V → ℝ} (hw : ∀ v, 0 < w v)
    (s t : Finset V) :
    weightedIntersection w s s + weightedIntersection w t t =
      2 * weightedIntersection w s t ↔ s = t := by
  classical
  constructor
  · intro h
    have hsum : (∑ v : V, if (v ∈ s ∧ v ∉ t) ∨ (v ∉ s ∧ v ∈ t) then w v else 0) = 0 := by
      rw [← weightedIntersection_difference, h, sub_self]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun v (_ : v ∈ (Finset.univ : Finset V)) => by
        split_ifs <;> first | exact (hw v).le | exact le_rfl)).mp hsum
    ext v
    by_contra hn
    have hn' : (v ∈ s ∧ v ∉ t) ∨ (v ∉ s ∧ v ∈ t) := by
      by_cases hs : v ∈ s <;> by_cases ht : v ∈ t <;> simp_all
    have hzero := hz v (Finset.mem_univ v)
    simp only [if_pos hn'] at hzero
    exact (ne_of_gt (hw v)) hzero
  · rintro rfl
    ring

end WeightedIntersections

/-- The sum of two positive degrees and the sum of their reciprocals
determine the two degrees up to permutation. -/
theorem degree_pair_unique {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : a + b = c + d) (hi : a⁻¹ + b⁻¹ = c⁻¹ + d⁻¹) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h₁ : a⁻¹ + b⁻¹ = (a + b) / (a * b) := by
    field_simp [ne_of_gt ha, ne_of_gt hb] <;> ring
  have h₂ : c⁻¹ + d⁻¹ = (c + d) / (c * d) := by
    field_simp [ne_of_gt hc, ne_of_gt hd] <;> ring
  rw [h₁, h₂] at hi
  have hcross := (div_eq_div_iff (ne_of_gt (mul_pos ha hb))
    (ne_of_gt (mul_pos hc hd))).mp hi
  rw [← hs] at hcross
  have hz : (a + b) * (a * b - c * d) = 0 := by
    nlinarith only [hcross]
  have hp : a * b = c * d :=
    sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (ne_of_gt (add_pos ha hb)))
  have hroot : (a - c) * (a - d) = 0 := by
    have hmul := congrArg (fun x : ℝ => a * x) hs
    dsimp at hmul
    nlinarith only [hmul, hp]
  rcases mul_eq_zero.mp hroot with h | h
  · have hac := sub_eq_zero.mp h
    exact Or.inl ⟨hac, by linarith only [hs, hac]⟩
  · have had := sub_eq_zero.mp h
    exact Or.inr ⟨had, by linarith only [hs, had]⟩

/-- For three vertices, the internal degrees determine each internal edge. -/
theorem three_vertex_edge_formula (e₁₂ e₁₃ e₂₃ : ℝ) :
    e₁₂ = ((e₁₂ + e₁₃) + (e₁₂ + e₂₃) - (e₁₃ + e₂₃)) / 2 := by
  ring

/-- Two symmetric zero-diagonal adjacency arrays on three vertices with
the same row sums coincide. -/
theorem three_vertex_edges_unique {A B : Fin 3 → Fin 3 → ℝ}
    (hAs : ∀ i j, A i j = A j i) (hBs : ∀ i j, B i j = B j i)
    (hAd : ∀ i, A i i = 0) (hBd : ∀ i, B i i = 0)
    (hrow : ∀ i, ∑ j, A i j = ∑ j, B i j) : A = B := by
  have h0 := hrow 0
  have h1 := hrow 1
  have h2 := hrow 2
  simp only [Fin.sum_univ_three, hAd, hBd, zero_add, add_zero] at h0 h1 h2
  rw [hAs 1 0, hBs 1 0] at h1
  rw [hAs 2 0, hBs 2 0, hAs 2 1, hBs 2 1] at h2
  have h01 : A 0 1 = B 0 1 := by linarith only [h0, h1, h2]
  have h02 : A 0 2 = B 0 2 := by linarith only [h0, h1, h2]
  have h12 : A 1 2 = B 1 2 := by linarith only [h0, h1, h2]
  funext i j
  fin_cases i <;> fin_cases j
  all_goals first
    | rw [hAd, hBd]
    | exact h01
    | exact h02
    | exact h12
    | rw [hAs, hBs]; first | exact h01 | exact h02 | exact h12

end GraphReconstruction
