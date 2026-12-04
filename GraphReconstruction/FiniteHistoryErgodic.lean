module

public import GraphReconstruction.WordLaw
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic

/-!
# Finite-history estimates for the ergodic theorem

The simple random walk need not be aperiodic. We use the initial-path
recursion in WordLaw rather than a convergence theorem for powers of
an aperiodic transition matrix.

The expectation of a function of a finite history is a finite sum.
The conditional one-step residuals have zero cross moments and a
uniform second-moment bound. These estimates are for the actual
trajectory measure, with arbitrary starting vertex.

The finite-prefix integration method is also used in Raphael Coelho,
MathFin, Probability/Discrete/MarkovErgodic.lean (Apache-2.0).
The proofs below are for this project's existing trajectory measure.
-/

@[expose] public section

open Finset Function MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators Matrix ENNReal

namespace GraphReconstruction

variable {n : ℕ} [Nontrivial (Fin n)]

theorem actualTransitionMatrix_nonneg (G : RootedGraph n) (u v : Fin n) :
    0 ≤ actualTransitionMatrix G u v := ENNReal.toReal_nonneg

theorem actualTransitionMatrix_le_one (G : RootedGraph n) (u v : Fin n) :
    actualTransitionMatrix G u v ≤ 1 := by
  change (walkStepMeasure G u).real {v} ≤ 1
  exact measureReal_le_one

theorem actualTransitionMatrix_rowSum (G : RootedGraph n) (u : Fin n) :
    ∑ v : Fin n, actualTransitionMatrix G u v = 1 := by
  have h := integral_fintype
    (μ := walkStepMeasure G u)
    (f := fun _ : Fin n => (1 : ℝ)) Integrable.of_finite
  simpa [actualTransitionMatrix, measureReal_def, smul_eq_mul] using h.symm

theorem integrable_initialHistory (G : RootedGraph n) (t : ℕ)
    (f : InitialPath (Fin n) t → ℝ) :
    Integrable (fun x : ℕ → Fin n => f (frestrictLe t x)) (walkTrajectory G) := by
  have hf : Integrable f ((walkTrajectory G).map (frestrictLe t)) :=
    Integrable.of_finite
  exact hf.comp_measurable (measurable_frestrictLe t)

/-- Integration of an arbitrary function of the initial history. -/
theorem integral_initialHistory (G : RootedGraph n) (t : ℕ)
    (f : InitialPath (Fin n) t → ℝ) :
    (∫ x, f (frestrictLe t x) ∂walkTrajectory G) =
      ∑ y : InitialPath (Fin n) t, initialPathMass G t y * f y := by
  have hf : Integrable f ((walkTrajectory G).map (frestrictLe t)) :=
    Integrable.of_finite
  rw [← integral_map (measurable_frestrictLe t).aemeasurable
    hf.aestronglyMeasurable, integral_fintype hf]
  simp only [initialPathMass, measureReal_def, smul_eq_mul]

/-- The centered indicator of a prescribed next vertex. -/
noncomputable def nextResidual (G : RootedGraph n) (u v w : Fin n) : ℝ :=
  (if w = v then 1 else 0) - actualTransitionMatrix G u v

theorem nextResidual_abs_le (G : RootedGraph n) (u v w : Fin n) :
    |nextResidual G u v w| ≤ 1 := by
  unfold nextResidual
  have h₀ := actualTransitionMatrix_nonneg G u v
  have h₁ := actualTransitionMatrix_le_one G u v
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

theorem nextResidual_weighted_sum_zero (G : RootedGraph n) (u v : Fin n) :
    ∑ w : Fin n, actualTransitionMatrix G u w * nextResidual G u v w = 0 := by
  unfold nextResidual
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    actualTransitionMatrix_rowSum, one_mul]
  have h : (∑ w : Fin n, actualTransitionMatrix G u w *
      (if w = v then (1 : ℝ) else 0)) = actualTransitionMatrix G u v := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hw
      simp [hw]
    · simp
  rw [h, sub_self]

/-- A centered next-step indicator has zero expectation after multiplication
by any function of the history up to the preceding time. -/
theorem integral_history_nextResidual_zero (G : RootedGraph n) (t : ℕ)
    (H : InitialPath (Fin n) t → ℝ) (v : Fin n) :
    (∫ x : ℕ → Fin n, H (frestrictLe t x) *
      nextResidual G (x t) v (x (t+1)) ∂walkTrajectory G) = 0 := by
  classical
  let f : InitialPath (Fin n) (t+1) → ℝ := fun x =>
    H (initialRestrict x) *
      nextResidual G (initialLast (initialRestrict x)) v (initialLast x)
  change (∫ x, f (frestrictLe (t+1) x) ∂walkTrajectory G) = 0
  rw [integral_initialHistory]
  calc
    _ = ∑ q : InitialPath (Fin n) t × Fin n,
        initialPathMass G (t+1) (initialAppend q.1 q.2) *
          f (initialAppend q.1 q.2) :=
      Fintype.sum_equiv (initialSplitEquiv (Fin n) t) _ _ (fun x => by simp)
    _ = ∑ y : InitialPath (Fin n) t, (initialPathMass G t y * H y) *
        (∑ w : Fin n, actualTransitionMatrix G (initialLast y) w *
          nextResidual G (initialLast y) v w) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      rw [initialPathMass_append]
      simp only [f, initialRestrict_append, initialLast_append]
      ring
    _ = 0 := by simp [nextResidual_weighted_sum_zero]

/-- Residuals for a sequence of bounded functions of the finite histories. -/
noncomputable def historyResidual (G : RootedGraph n)
    (H : (t : ℕ) → InitialPath (Fin n) t → ℝ) (v : ℕ → Fin n)
    (t : ℕ) (x : ℕ → Fin n) : ℝ :=
  H t (frestrictLe t x) * nextResidual G (x t) (v t) (x (t+1))

private noncomputable def residualOnHistory (G : RootedGraph n)
    (H : (t : ℕ) → InitialPath (Fin n) t → ℝ) (v : ℕ → Fin n)
    (t s : ℕ) (h : t+1 ≤ s) (y : InitialPath (Fin n) s) : ℝ :=
  H t (fun i => y ⟨i.val, Finset.mem_Iic.mpr
    ((Finset.mem_Iic.mp i.property).trans (by omega))⟩) *
      nextResidual G (y ⟨t, Finset.mem_Iic.mpr (by omega)⟩) (v t)
        (y ⟨t+1, Finset.mem_Iic.mpr h⟩)

private theorem residualOnHistory_eq (G : RootedGraph n)
    (H : (t : ℕ) → InitialPath (Fin n) t → ℝ) (v : ℕ → Fin n)
    (t s : ℕ) (h : t+1 ≤ s) (x : ℕ → Fin n) :
    residualOnHistory G H v t s h (frestrictLe s x) = historyResidual G H v t x := rfl

theorem historyResidual_abs_le (G : RootedGraph n)
    (H : (t : ℕ) → InitialPath (Fin n) t → ℝ) (v : ℕ → Fin n)
    (hH : ∀ t y, |H t y| ≤ 1) (t : ℕ) (x : ℕ → Fin n) :
    |historyResidual G H v t x| ≤ 1 := by
  rw [historyResidual, abs_mul]
  simpa using mul_le_mul (hH t _) (nextResidual_abs_le G (x t) (v t) (x (t+1)))
    (abs_nonneg _) (zero_le_one : (0:ℝ) ≤ 1)

theorem historyResidual_integral_zero (G : RootedGraph n)
    (H : (t : ℕ) → InitialPath (Fin n) t → ℝ) (v : ℕ → Fin n) (t : ℕ) :
    (∫ x, historyResidual G H v t x ∂walkTrajectory G) = 0 :=
  integral_history_nextResidual_zero G t (H t) (v t)

/-- Orthogonality of residuals at different times, proved directly from the
finite-history recursion of the actual random walk. -/
theorem historyResidual_cross_integral_zero (G : RootedGraph n)
    (H : (t : ℕ) → InitialPath (Fin n) t → ℝ) (v : ℕ → Fin n)
    {i j : ℕ} (h : i < j) :
    (∫ x, historyResidual G H v i x * historyResidual G H v j x
      ∂walkTrajectory G) = 0 := by
  let K : InitialPath (Fin n) j → ℝ := fun y =>
    residualOnHistory G H v i j h y * H j y
  have he : (fun x : ℕ → Fin n =>
      historyResidual G H v i x * historyResidual G H v j x) =
      fun x => K (frestrictLe j x) *
        nextResidual G (x j) (v j) (x (j+1)) := by
    funext x
    simp only [K, residualOnHistory_eq, historyResidual]
    ring
  rw [he]
  exact integral_history_nextResidual_zero G j K (v j)

theorem integrable_historyResidual_mul (G : RootedGraph n)
    (H : (t : ℕ) → InitialPath (Fin n) t → ℝ) (v : ℕ → Fin n) (i j : ℕ) :
    Integrable (fun x => historyResidual G H v i x * historyResidual G H v j x)
      (walkTrajectory G) := by
  let s := max i j + 1
  have hi : i+1 ≤ s := Nat.succ_le_succ (le_max_left _ _)
  have hj : j+1 ≤ s := Nat.succ_le_succ (le_max_right _ _)
  let f : InitialPath (Fin n) s → ℝ := fun y =>
    residualOnHistory G H v i s hi y * residualOnHistory G H v j s hj y
  simpa only [f, residualOnHistory_eq] using integrable_initialHistory G s f

/-- The second moment of the sum of N bounded residuals is at most N.
No independence or aperiodicity assumption is needed. -/
theorem historyResidual_sum_sq_le (G : RootedGraph n)
    (H : (t : ℕ) → InitialPath (Fin n) t → ℝ) (v : ℕ → Fin n)
    (hH : ∀ t y, |H t y| ≤ 1) (N : ℕ) :
    (∫ x, (∑ i ∈ Finset.range N, historyResidual G H v i x)^2
      ∂walkTrajectory G) ≤ (N:ℝ) := by
  let D := historyResidual G H v
  have hi (i j : ℕ) : Integrable (fun x => D i x * D j x) (walkTrajectory G) :=
    integrable_historyResidual_mul G H v i j
  have hdiag (i : ℕ) : (∫ x, D i x * D i x ∂walkTrajectory G) ≤ 1 := by
    have he : (∫ _ : ℕ → Fin n, (1:ℝ) ∂walkTrajectory G) = 1 := by simp
    rw [← he]
    apply integral_mono (hi i i) (integrable_const 1)
    intro x
    have h := (abs_le.mp (historyResidual_abs_le G H v hH i x))
    change -1 ≤ D i x ∧ D i x ≤ 1 at h
    nlinarith [mul_nonneg (show 0 ≤ 1 - D i x by linarith)
      (show 0 ≤ 1 + D i x by linarith)]
  have hoff (i j : ℕ) (hne : i ≠ j) :
      (∫ x, D i x * D j x ∂walkTrajectory G) = 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact historyResidual_cross_integral_zero G H v h
    · simpa only [mul_comm] using historyResidual_cross_integral_zero G H v h
  change (∫ x, (∑ i ∈ Finset.range N, D i x)^2 ∂walkTrajectory G) ≤ _
  simp only [pow_two, Finset.sum_mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j)]
  calc
    _ ≤ ∑ i ∈ Finset.range N, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i hi'
      rw [Finset.sum_eq_single i]
      · exact hdiag i
      · intro j _ hji
        exact hoff i j hji.symm
      · exact fun h => (h hi').elim
    _ = _ := by simp

/-- The second moment of the empirical residual average tends to zero.
This applies in particular to indicator functions of finite words. -/
theorem historyResidual_average_sq_le (G : RootedGraph n)
    (H : (t : ℕ) → InitialPath (Fin n) t → ℝ) (v : ℕ → Fin n)
    (hH : ∀ t y, |H t y| ≤ 1) {N : ℕ} (hN : 0 < N) :
    (∫ x, ((∑ i ∈ Finset.range N, historyResidual G H v i x)/(N:ℝ))^2
      ∂walkTrajectory G) ≤ 1/(N:ℝ) := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have he : (fun x => ((∑ i ∈ Finset.range N, historyResidual G H v i x)/(N:ℝ))^2) =
      fun x => ((N:ℝ)⁻¹)^2 * (∑ i ∈ Finset.range N, historyResidual G H v i x)^2 := by
    funext x
    simp only [div_eq_mul_inv, mul_pow]
    ring
  rw [he, integral_const_mul]
  calc
    _ ≤ ((N:ℝ)⁻¹)^2 * (N:ℝ) :=
      mul_le_mul_of_nonneg_left (historyResidual_sum_sq_le G H v hH N) (sq_nonneg _)
    _ = _ := by field_simp [ne_of_gt hn] <;> ring

end GraphReconstruction
