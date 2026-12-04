module

public import GraphReconstruction.WordLaw
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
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

open Finset Function MeasureTheory Preorder ProbabilityTheory Filter Topology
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
      Fintype.sum_equiv (initialSplitEquiv (Fin n) t) _ _ (fun x => by
        change initialPathMass G (t+1) x * f x =
          initialPathMass G (t+1) (initialAppend (initialRestrict x) (initialLast x)) *
            f (initialAppend (initialRestrict x) (initialLast x))
        rw [initialAppend_restrict_last])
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


/-- Integrability of the square of the residual average. -/
theorem integrable_historyResidual_average_sq (G : RootedGraph n)
    (H : (t : ℕ) → InitialPath (Fin n) t → ℝ) (v : ℕ → Fin n) (N : ℕ) :
    Integrable (fun x => ((∑ i ∈ Finset.range N, historyResidual G H v i x)/(N:ℝ))^2)
      (walkTrajectory G) := by
  have hi (i j : ℕ) := integrable_historyResidual_mul G H v i j
  have hf : Integrable
      (fun x => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        historyResidual G H v i x * historyResidual G H v j x) (walkTrajectory G) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))
  have he : (fun x => ((∑ i ∈ Finset.range N, historyResidual G H v i x)/(N:ℝ))^2) =
      fun x => ((N:ℝ)⁻¹)^2 * (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        historyResidual G H v i x * historyResidual G H v j x) := by
    funext x
    simp only [← Finset.sum_mul_sum, div_eq_mul_inv, pow_two]
    ring
  rw [he]
  exact hf.const_mul _

/-- Chebyshev's inequality for the residual average. -/
theorem historyResidual_average_tail_le (G : RootedGraph n)
    (H : (t : ℕ) → InitialPath (Fin n) t → ℝ) (v : ℕ → Fin n)
    (hH : ∀ t y, |H t y| ≤ 1) {N : ℕ} (hN : 0 < N)
    {ε : ℝ} (hε : 0 < ε) :
    (walkTrajectory G).real
      {x | ε ≤ |(∑ i ∈ Finset.range N, historyResidual G H v i x)/(N:ℝ)|} ≤
        1 / (ε^2 * (N:ℝ)) := by
  let f : (ℕ → Fin n) → ℝ := fun x =>
    (∑ i ∈ Finset.range N, historyResidual G H v i x)/(N:ℝ)
  let A := {x | ε ≤ |f x|}
  let B := {x | ε^2 ≤ (f x)^2}
  have hAB : A ⊆ B := by
    intro x hx
    change ε ≤ |f x| at hx
    change ε^2 ≤ f x ^ 2
    have h := mul_le_mul hx hx hε.le (abs_nonneg _)
    simpa only [← pow_two, sq_abs] using h
  have hint : Integrable (fun x => (f x)^2) (walkTrajectory G) :=
    integrable_historyResidual_average_sq G H v N
  have hb : ε^2 * (walkTrajectory G).real B ≤
      ∫ x, (f x)^2 ∂walkTrajectory G :=
    mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (fun _ => sq_nonneg _)) hint _
  have hbound : ε^2 * (walkTrajectory G).real A ≤ 1/(N:ℝ) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hAB) (sq_nonneg ε)).trans
      (hb.trans (historyResidual_average_sq_le G H v hH hN))
  change (walkTrajectory G).real A ≤ _
  apply (le_div_iff₀ (mul_pos (sq_pos_of_pos hε) (Nat.cast_pos.mpr hN))).mpr
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have h' := (le_div_iff₀ hn).mp hbound
  convert h' using 1 <;> ring

/-- Almost surely, the residual average converges to zero along square
sample sizes. The summability needed for Borel--Cantelli follows from the
second-moment estimate, not from independence. -/
theorem historyResidual_ae_tendsto_squares (G : RootedGraph n)
    (H : (t : ℕ) → InitialPath (Fin n) t → ℝ) (v : ℕ → Fin n)
    (hH : ∀ t y, |H t y| ≤ 1) :
    ∀ᵐ x ∂walkTrajectory G,
      Tendsto (fun k : ℕ => (∑ i ∈ Finset.range ((k+1)^2),
        historyResidual G H v i x)/(((k+1)^2:ℕ):ℝ)) atTop (𝓝 0) := by
  let a : ℕ → (ℕ → Fin n) → ℝ := fun k x =>
    (∑ i ∈ Finset.range ((k+1)^2), historyResidual G H v i x)/(((k+1)^2:ℕ):ℝ)
  have hevent (ε : ℝ) (hε : 0 < ε) :
      ∀ᵐ x ∂walkTrajectory G, ∀ᶠ k : ℕ in atTop, |a k x| < ε := by
    let E : ℕ → Set (ℕ → Fin n) := fun k => {x | ε ≤ |a k x|}
    let b : ℕ → ℝ := fun k => 1/(ε^2 * (((k+1)^2:ℕ):ℝ))
    have hs : Summable b := by
      have hbase : Summable (fun k : ℕ => 1/(k:ℝ)^2) :=
        Real.summable_one_div_nat_pow.mpr (by decide)
      have hsucc := hbase.comp_injective Nat.succ_injective
      have hscaled := hsucc.mul_left (1/ε^2)
      refine hscaled.congr (fun k => ?_)
      dsimp [b,Function.comp_def]
      push_cast
      field_simp [ne_of_gt hε, show (k:ℝ)+1 ≠ 0 by positivity] <;> ring
    have hle (k : ℕ) : walkTrajectory G (E k) ≤ ENNReal.ofReal (b k) := by
      have h := historyResidual_average_tail_le G H v hH
        (N := (k+1)^2) (by positivity) hε
      change (walkTrajectory G).real (E k) ≤ b k at h
      rw [← ENNReal.ofReal_toReal (measure_ne_top (walkTrajectory G) (E k))]
      exact ENNReal.ofReal_le_ofReal h
    have hsum : (∑' k, walkTrajectory G (E k)) ≠ ∞ :=
      ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hle)
    filter_upwards [ae_eventually_notMem hsum] with x hx
    exact hx.mono (fun k hk => lt_of_not_ge hk)
  have hall : ∀ᵐ x ∂walkTrajectory G, ∀ r : ℕ,
      ∀ᶠ k : ℕ in atTop, |a k x| < 1/((r:ℝ)+1) :=
    ae_all_iff.mpr (fun r => hevent _ (by positivity))
  filter_upwards [hall] with x hx
  change Tendsto (fun k => a k x) atTop (𝓝 0)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨r,hr⟩ := exists_nat_gt (1/ε)
  have hsmall : 1/((r:ℝ)+1) < ε := by
    have h := (div_lt_iff₀ hε).mp hr
    apply (div_lt_iff₀ (show 0 < (r:ℝ)+1 by positivity)).mpr
    linarith only [h,hε]
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hx r)
  exact ⟨K,fun k hk => by simpa [Real.dist_eq] using (hK k hk).trans hsmall⟩

/-- A deterministic bound on the difference of two partial sums of
increments of absolute value at most one. -/
theorem abs_sum_range_sub_le_of_bounded (a : ℕ → ℝ)
    (ha : ∀ i, |a i| ≤ 1) {M N : ℕ} (hMN : M ≤ N) :
    |(∑ i ∈ Finset.range N, a i) - (∑ i ∈ Finset.range M, a i)| ≤ ((N-M:ℕ):ℝ) := by
  have he : (∑ i ∈ Finset.range N, a i) =
      (∑ i ∈ Finset.range M, a i) +
        (∑ i ∈ Finset.range (N-M), a (M+i)) := by
    calc
      _ = ∑ i ∈ Finset.range (M+(N-M)), a i := by rw [Nat.add_sub_of_le hMN]
      _ = _ := Finset.sum_range_add a M (N-M)
  rw [he, add_sub_cancel_left]
  calc
    _ ≤ ∑ i ∈ Finset.range (N-M), |a (M+i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (N-M), (1:ℝ) := Finset.sum_le_sum (fun _ _ => ha _)
    _ = _ := by simp

/-- Interpolation between square sample sizes. -/
theorem average_tendsto_zero_of_squares (a : ℕ → ℝ)
    (ha : ∀ i, |a i| ≤ 1)
    (h : Tendsto (fun k : ℕ => (∑ i ∈ Finset.range ((k+1)^2), a i) /
      (((k+1)^2:ℕ):ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, a i)/(N:ℝ)) atTop (𝓝 0) := by
  let S : ℕ → ℝ := fun N => ∑ i ∈ Finset.range N, a i
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := (Metric.tendsto_atTop.mp h) (ε/2) (by positivity)
  obtain ⟨R,hR⟩ := exists_nat_gt (4/ε)
  let B := max (K+1) (R+1)
  refine ⟨B^2, ?_⟩
  intro N hN
  let k := N.sqrt
  let M := k^2
  have hBk : B ≤ k := Nat.le_sqrt'.mpr hN
  have hKk : K+1 ≤ k := (le_max_left _ _).trans hBk
  have hRk : R+1 ≤ k := (le_max_right _ _).trans hBk
  have hk : 0 < k := by omega
  have hMN : M ≤ N := Nat.sqrt_le' N
  have hM : 0 < M := by dsimp [M]; positivity
  have hN' : 0 < N := hM.trans_le hMN
  have hKr : K ≤ k-1 := by omega
  have hnear := hK (k-1) hKr
  have he : k-1+1 = k := Nat.sub_add_cancel (by omega)
  rw [he, Real.dist_eq, sub_zero] at hnear
  change |S M/(M:ℝ)| < ε/2 at hnear
  have hdiff : |S N-S M| ≤ ((N-M:ℕ):ℝ) :=
    abs_sum_range_sub_le_of_bounded a ha hMN
  have hsum : |S N| ≤ |S M|+((N-M:ℕ):ℝ) := by
    calc
      |S N| = |S M+(S N-S M)| := by congr 1; ring
      _ ≤ |S M|+|S N-S M| := abs_add_le _ _
      _ ≤ _ := add_le_add (le_refl _) hdiff
  have hMreal : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  have hNreal : 0 < (N:ℝ) := Nat.cast_pos.mpr hN'
  have hkreal : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have htail : N-M ≤ 2*k := by
    have hh := Nat.sqrt_le_add N
    change N ≤ k*k+k+k at hh
    dsimp [M]
    rw [pow_two]
    omega
  have htailreal : ((N-M:ℕ):ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast htail
  have hMleN : (M:ℝ) ≤ (N:ℝ) := by exact_mod_cast hMN
  have hsmall : 2/(k:ℝ) < ε/2 := by
    have hRreal : (R:ℝ) < (k:ℝ) := by exact_mod_cast (show R < k by omega)
    have hh := (div_lt_iff₀ hε).mp (hR.trans hRreal)
    apply (div_lt_iff₀ hkreal).mpr
    nlinarith only [hh]
  have htaildiv : ((N-M:ℕ):ℝ)/(N:ℝ) ≤ 2/(k:ℝ) := by
    calc
      _ ≤ 2*(k:ℝ)/(N:ℝ) := div_le_div_of_nonneg_right htailreal hNreal.le
      _ ≤ 2*(k:ℝ)/(M:ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hMreal hMleN
      _ = _ := by
        dsimp [M]
        push_cast
        field_simp [ne_of_gt hkreal] <;> ring
  have hmain : |S M|/(N:ℝ) ≤ |S M/(M:ℝ)| := by
    rw [abs_div,abs_of_pos hMreal]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hMreal hMleN
  rw [Real.dist_eq,sub_zero]
  change |S N/(N:ℝ)| < ε
  rw [abs_div,abs_of_pos hNreal]
  calc
    _ ≤ (|S M|+((N-M:ℕ):ℝ))/(N:ℝ) :=
      div_le_div_of_nonneg_right hsum hNreal.le
    _ = |S M|/(N:ℝ)+((N-M:ℕ):ℝ)/(N:ℝ) := add_div _ _ _
    _ ≤ |S M/(M:ℝ)|+2/(k:ℝ) := add_le_add hmain htaildiv
    _ < ε := by linarith only [hnear,hsmall]

/-- Strong law for the bounded history residuals of the actual walk.
This theorem applies from every starting vertex, also on bipartite graphs. -/
theorem historyResidual_ae_tendsto_zero (G : RootedGraph n)
    (H : (t : ℕ) → InitialPath (Fin n) t → ℝ) (v : ℕ → Fin n)
    (hH : ∀ t y, |H t y| ≤ 1) :
    ∀ᵐ x ∂walkTrajectory G,
      Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N,
        historyResidual G H v i x)/(N:ℝ)) atTop (𝓝 0) := by
  filter_upwards [historyResidual_ae_tendsto_squares G H v hH] with x hx
  exact average_tendsto_zero_of_squares (fun i => historyResidual G H v i x)
    (fun i => historyResidual_abs_le G H v hH i x) hx

end GraphReconstruction
