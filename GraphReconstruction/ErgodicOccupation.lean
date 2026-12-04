module

public import GraphReconstruction.FiniteHistoryErgodic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Occupation frequencies for connected finite graphs

We identify the limiting empirical measure by the graph Dirichlet form.
The proof requires connectedness, not aperiodicity. The residual strong
law in FiniteHistoryErgodic supplies asymptotic stationarity of the
empirical measure for the actual trajectory.
-/

@[expose] public section

open Finset Function Filter Topology MeasureTheory
open scoped BigOperators Matrix

namespace GraphReconstruction

variable {n : ℕ} [Nontrivial (Fin n)]

noncomputable def walkDegree (G : RootedGraph n) (v : Fin n) : ℝ :=
  (walkNeighbours G v).card

noncomputable def walkEdgeIndicator (G : RootedGraph n) (u v : Fin n) : ℝ :=
  @ite ℝ (G.graph.val.Adj u v) (Classical.propDecidable _) 1 0

theorem walkDegree_ge_one (G : RootedGraph n) (v : Fin n) : 1 ≤ walkDegree G v := by
  unfold walkDegree
  exact_mod_cast (walkNeighbours_nonempty G v).card_pos

theorem walkDegree_pos (G : RootedGraph n) (v : Fin n) : 0 < walkDegree G v :=
  zero_lt_one.trans_le (walkDegree_ge_one G v)

theorem walkEdgeIndicator_nonneg (G : RootedGraph n) (u v : Fin n) :
    0 ≤ walkEdgeIndicator G u v := by
  classical
  unfold walkEdgeIndicator
  split_ifs <;> norm_num

theorem walkEdgeIndicator_symm (G : RootedGraph n) (u v : Fin n) :
    walkEdgeIndicator G u v = walkEdgeIndicator G v u := by
  classical
  unfold walkEdgeIndicator
  rw [G.graph.val.adj_comm u v]

theorem walkEdgeIndicator_sum (G : RootedGraph n) (u : Fin n) :
    ∑ v : Fin n, walkEdgeIndicator G u v = walkDegree G u := by
  classical
  unfold walkEdgeIndicator walkDegree
  rw [← Finset.sum_filter]
  simp [walkNeighbours, nsmul_eq_mul]

theorem actualTransitionMatrix_eq_edge_div_degree (G : RootedGraph n) (u v : Fin n) :
    actualTransitionMatrix G u v = walkEdgeIndicator G u v / walkDegree G u := by
  classical
  change (walkStepMeasure G u {v}).toReal = _
  rw [walkStepMeasure_singleton]
  by_cases h : G.graph.val.Adj u v <;>
    simp [h,walkEdgeIndicator,walkDegree,one_div]

/-- The stationary mass of a vertex. The denominator is the sum of
the degrees, which is twice the number of edges. -/
noncomputable def stationaryVertexMass (G : RootedGraph n) (v : Fin n) : ℝ :=
  walkDegree G v / ∑ u : Fin n, walkDegree G u

theorem totalWalkDegree_pos (G : RootedGraph n) :
    0 < ∑ v : Fin n, walkDegree G v := by
  have h : walkDegree G G.root ≤ ∑ v : Fin n, walkDegree G v :=
    Finset.single_le_sum (fun v _ => (walkDegree_pos G v).le) (Finset.mem_univ _)
  exact (walkDegree_pos G G.root).trans_le h

theorem stationaryVertexMass_sum (G : RootedGraph n) :
    ∑ v : Fin n, stationaryVertexMass G v = 1 := by
  unfold stationaryVertexMass
  rw [← Finset.sum_div, div_self (ne_of_gt (totalWalkDegree_pos G))]

theorem stationaryVertexMass_detailedBalance (G : RootedGraph n) (u v : Fin n) :
    stationaryVertexMass G u * actualTransitionMatrix G u v =
      stationaryVertexMass G v * actualTransitionMatrix G v u := by
  rw [actualTransitionMatrix_eq_edge_div_degree, actualTransitionMatrix_eq_edge_div_degree,
    walkEdgeIndicator_symm G v u]
  unfold stationaryVertexMass
  field_simp [ne_of_gt (walkDegree_pos G u), ne_of_gt (walkDegree_pos G v),
    ne_of_gt (totalWalkDegree_pos G)] <;> ring

theorem stationaryVertexMass_stationary (G : RootedGraph n) (v : Fin n) :
    ∑ u : Fin n, stationaryVertexMass G u * actualTransitionMatrix G u v =
      stationaryVertexMass G v := by
  simp_rw [stationaryVertexMass_detailedBalance G _ v]
  rw [← Finset.mul_sum, actualTransitionMatrix_rowSum, mul_one]

/-- Stationarity residual for a vector of vertex masses. -/
noncomputable def stationarityResidual (G : RootedGraph n) (p : Fin n → ℝ) (v : Fin n) : ℝ :=
  p v - ∑ u : Fin n, p u * actualTransitionMatrix G u v

/-- Sum of squared differences over ordered adjacent pairs. -/
noncomputable def walkDirichletEnergy (G : RootedGraph n) (f : Fin n → ℝ) : ℝ :=
  ∑ u : Fin n, ∑ v : Fin n, walkEdgeIndicator G u v * (f u-f v)^2

theorem walkDirichletEnergy_nonneg (G : RootedGraph n) (f : Fin n → ℝ) :
    0 ≤ walkDirichletEnergy G f :=
  Finset.sum_nonneg (fun u _ =>
    Finset.sum_nonneg (fun v _ => mul_nonneg (walkEdgeIndicator_nonneg G u v) (sq_nonneg _)))

/-- The energy identity for the graph, with ordered adjacent pairs. -/
theorem walkDirichletEnergy_eq (G : RootedGraph n) (f : Fin n → ℝ) :
    walkDirichletEnergy G f =
      2 * ∑ u : Fin n, f u *
        (walkDegree G u * f u - ∑ v : Fin n, walkEdgeIndicator G u v * f v) := by
  let Q : ℝ := ∑ u : Fin n, walkDegree G u * (f u)^2
  let R : ℝ := ∑ u : Fin n, f u * (∑ v : Fin n, walkEdgeIndicator G u v * f v)
  have h1 : (∑ u : Fin n, ∑ v : Fin n, walkEdgeIndicator G u v * (f u)^2) = Q := by
    unfold Q
    apply Finset.sum_congr rfl
    intro u _
    rw [← Finset.sum_mul, walkEdgeIndicator_sum]
  have h2 : (∑ u : Fin n, ∑ v : Fin n, walkEdgeIndicator G u v * (f v)^2) = Q := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ v : Fin n, ∑ u : Fin n, walkEdgeIndicator G v u * (f v)^2 := by
        apply Finset.sum_congr rfl
        intro v _
        apply Finset.sum_congr rfl
        intro u _
        rw [walkEdgeIndicator_symm G u v]
      _ = _ := h1
  have h3 : (∑ u : Fin n, ∑ v : Fin n,
      2*(f u*(walkEdgeIndicator G u v*f v))) = 2*R := by
    unfold R
    simp only [← Finset.mul_sum]
  have h4 : (∑ u : Fin n, f u*(walkDegree G u*f u)) = Q := by
    unfold Q
    apply Finset.sum_congr rfl
    intro u _
    ring
  unfold walkDirichletEnergy
  calc
    _ = ∑ u : Fin n, ∑ v : Fin n,
      (walkEdgeIndicator G u v*(f u)^2 + walkEdgeIndicator G u v*(f v)^2 -
        2*(f u*(walkEdgeIndicator G u v*f v))) := by
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = Q+Q-2*R := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, h1,h2,h3]
    _ = _ := by
      simp only [mul_sub, Finset.sum_sub_distrib,h4]
      change Q+Q-2*R = 2*Q-2*R
      ring

theorem walkDirichletEnergy_residual (G : RootedGraph n) (p : Fin n → ℝ) :
    walkDirichletEnergy G (fun v => p v / walkDegree G v) =
      2 * ∑ v : Fin n, (p v / walkDegree G v) * stationarityResidual G p v := by
  rw [walkDirichletEnergy_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  have hd : walkDegree G v * (p v / walkDegree G v) = p v := by
    field_simp [ne_of_gt (walkDegree_pos G v)]
  have he : (∑ u : Fin n, walkEdgeIndicator G v u*(p u/walkDegree G u)) =
      ∑ u : Fin n, p u * actualTransitionMatrix G u v := by
    apply Finset.sum_congr rfl
    intro u _
    rw [actualTransitionMatrix_eq_edge_div_degree, walkEdgeIndicator_symm G v u]
    ring
  rw [hd,he]
  rfl

theorem edgeDifference_sq_le_energy (G : RootedGraph n) (f : Fin n → ℝ)
    {u v : Fin n} (h : G.graph.val.Adj u v) :
    (f u-f v)^2 ≤ walkDirichletEnergy G f := by
  have h₁ : walkEdgeIndicator G u v*(f u-f v)^2 ≤
      ∑ w : Fin n, walkEdgeIndicator G u w*(f u-f w)^2 :=
    Finset.single_le_sum (fun w _ =>
      mul_nonneg (walkEdgeIndicator_nonneg G u w) (sq_nonneg (f u-f w))) (Finset.mem_univ v)
  have h₂ : (∑ w : Fin n, walkEdgeIndicator G u w*(f u-f w)^2) ≤
      walkDirichletEnergy G f :=
    Finset.single_le_sum (s := (Finset.univ : Finset (Fin n)))
      (fun z _ => Finset.sum_nonneg (fun w _ =>
        mul_nonneg (walkEdgeIndicator_nonneg G z w) (sq_nonneg (f z-f w))))
      (Finset.mem_univ u)
  simpa [walkEdgeIndicator,h] using h₁.trans h₂

/-- An approximately stationary sequence of probability vectors on a
connected finite graph converges to its stationary distribution. -/
theorem tendsto_stationaryVertexMass_of_residual (G : RootedGraph n)
    (p : ℕ → Fin n → ℝ)
    (hp : ∀ N v, 0 ≤ p N v ∧ p N v ≤ 1)
    (htotal : ∀ᶠ N : ℕ in atTop, ∑ v : Fin n, p N v = 1)
    (hres : ∀ v : Fin n,
      Tendsto (fun N => stationarityResidual G (p N) v) atTop (𝓝 0)) :
    ∀ v : Fin n, Tendsto (fun N => p N v) atTop (𝓝 (stationaryVertexMass G v)) := by
  let f : ℕ → Fin n → ℝ := fun N v => p N v / walkDegree G v
  have hf (N : ℕ) (v : Fin n) : 0 ≤ f N v ∧ f N v ≤ 1 := by
    constructor
    · exact div_nonneg (hp N v).1 (walkDegree_pos G v).le
    · exact (div_le_iff₀ (walkDegree_pos G v)).mpr
        (by simpa using (hp N v).2.trans (walkDegree_ge_one G v))
  have hprod (v : Fin n) : Tendsto
      (fun N => f N v * stationarityResidual G (p N) v) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp (hres v) ε hε
    refine ⟨K,fun N hN => ?_⟩
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg (hf N v).1]
    have hm : f N v * |stationarityResidual G (p N) v| ≤
        |stationarityResidual G (p N) v| := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hf N v).2
        (abs_nonneg (stationarityResidual G (p N) v))
    exact hm.trans_lt (by simpa [Real.dist_eq] using hK N hN)
  have henergy : Tendsto (fun N => walkDirichletEnergy G (f N)) atTop (𝓝 0) := by
    have h := (tendsto_finsetSum (Finset.univ : Finset (Fin n))
      (fun v _ => hprod v)).const_mul 2
    simp only [Finset.sum_const_zero,mul_zero] at h
    simpa only [f,walkDirichletEnergy_residual] using h
  have hedge (u v : Fin n) (huv : G.graph.val.Adj u v) :
      Tendsto (fun N => f N u-f N v) atTop (𝓝 0) := by
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp henergy
    simp only [Real.sqrt_zero] at hs
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp hs ε hε
    refine ⟨K,fun N hN => ?_⟩
    have hh := Real.sqrt_le_sqrt (edgeDifference_sq_le_energy G (f N) huv)
    rw [Real.sqrt_sq_eq_abs] at hh
    rw [Real.dist_eq,sub_zero]
    exact hh.trans_lt (by simpa [Real.dist_eq,abs_of_nonneg (Real.sqrt_nonneg _)]
      using (hK N hN))
  have hall (u v : Fin n) : Tendsto (fun N => f N u-f N v) atTop (𝓝 0) := by
    have h := (SimpleGraph.reachable_iff_reflTransGen u v).mp
      (G.graph.property.preconnected u v)
    induction h with
    | refl => simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
    | tail _ hstep ih =>
      have hh := ih.add (hedge _ _ hstep)
      simp only [zero_add] at hh
      convert hh using 1
      funext N
      ring
  intro v
  let D : ℝ := ∑ u : Fin n, walkDegree G u
  have hD : 0 < D := totalWalkDegree_pos G
  have hsum : Tendsto
      (fun N => ∑ u : Fin n, walkDegree G u*(f N v-f N u)) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin n)) (fun u _ =>
      (hall v u).const_mul (walkDegree G u))
    simpa using h
  have he : ∀ᶠ N in atTop,
      (∑ u : Fin n, walkDegree G u*(f N v-f N u)) = D*f N v-1 := by
    filter_upwards [htotal] with N hN
    have hmul (u : Fin n) : walkDegree G u*f N u = p N u := by
      dsimp [f]
      field_simp [ne_of_gt (walkDegree_pos G u)]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmul, hN,D]
  have ht := hsum.congr' he
  have ht' := ht.add (tendsto_const_nhds (x := (1:ℝ)))
  have ht'' := ht'.div_const D
  simp only [zero_add] at ht''
  have hlimit : Tendsto (fun N => f N v) atTop (𝓝 (1/D)) := by
    refine ht''.congr (fun N => ?_)
    field_simp [ne_of_gt hD] <;> ring
  have hfinal := hlimit.const_mul (walkDegree G v)
  have heq (N : ℕ) : walkDegree G v*f N v = p N v := by
    dsimp [f]
    field_simp [ne_of_gt (walkDegree_pos G v)]
  simpa [heq,stationaryVertexMass,D,div_eq_mul_inv] using hfinal

/-- Empirical occupation mass at a vertex. -/
noncomputable def empiricalVertexMass (x : ℕ → Fin n) (N : ℕ) (v : Fin n) : ℝ :=
  (∑ t ∈ Finset.range N, if x t = v then (1:ℝ) else 0)/(N:ℝ)

theorem empiricalVertexMass_mem_Icc (x : ℕ → Fin n) (N : ℕ) (v : Fin n) :
    empiricalVertexMass x N v ∈ Set.Icc (0:ℝ) 1 := by
  unfold empiricalVertexMass
  constructor
  · exact div_nonneg (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) (by positivity)
  · by_cases h : N=0
    · simp [h]
    apply (div_le_iff₀ (show 0 < (N:ℝ) by exact_mod_cast Nat.pos_of_ne_zero h)).mpr
    rw [one_mul]
    calc
      _ ≤ ∑ _t ∈ Finset.range N, (1:ℝ) :=
        Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
      _ = _ := by simp

theorem empiricalVertexMass_sum (x : ℕ → Fin n) {N : ℕ} (hN : 0 < N) :
    ∑ v : Fin n, empiricalVertexMass x N v = 1 := by
  unfold empiricalVertexMass
  rw [← Finset.sum_div, Finset.sum_comm]
  simp [div_self (ne_of_gt (Nat.cast_pos.mpr hN : 0 < (N:ℝ)))]

/-- The occupation vector applied to the transition matrix equals the
empirical average of the transition probabilities along the path. -/
theorem empiricalVertexMass_mul_transition (G : RootedGraph n) (x : ℕ → Fin n)
    (N : ℕ) (v : Fin n) :
    (∑ u : Fin n, empiricalVertexMass x N u * actualTransitionMatrix G u v) =
      (∑ t ∈ Finset.range N, actualTransitionMatrix G (x t) v)/(N:ℝ) := by
  classical
  unfold empiricalVertexMass
  simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_eq_single (x t)]
  · simp
  · intro u _ hu
    simp [Ne.symm hu]
  · simp

/-- The endpoint discrepancy in the empirical arrival and departure counts. -/
theorem empiricalVertexMass_shift (x : ℕ → Fin n) (N : ℕ) (v : Fin n) :
    (∑ t ∈ Finset.range N, if x (t+1) = v then (1:ℝ) else 0) -
      (∑ t ∈ Finset.range N, if x t = v then (1:ℝ) else 0) =
        (if x N = v then (1:ℝ) else 0) - (if x 0 = v then (1:ℝ) else 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    linarith only [ih]

/-- The empirical stationarity residual differs from a bounded history
residual average only by the initial and final vertex indicators. -/
theorem empirical_stationarityResidual_eq (G : RootedGraph n) (x : ℕ → Fin n)
    (N : ℕ) (v : Fin n) :
    stationarityResidual G (empiricalVertexMass x N) v =
      (∑ t ∈ Finset.range N, historyResidual G (fun _ _ => 1) (fun _ => v) t x)/(N:ℝ) +
        ((if x 0 = v then (1:ℝ) else 0)-(if x N = v then (1:ℝ) else 0))/(N:ℝ) := by
  unfold stationarityResidual
  rw [empiricalVertexMass_mul_transition]
  unfold empiricalVertexMass
  simp only [historyResidual, nextResidual, one_mul, Finset.sum_sub_distrib]
  have h := empiricalVertexMass_shift x N v
  rw [← sub_div,← add_div]
  congr 1
  linarith only [h]

/-- Almost-sure convergence of all vertex occupation frequencies for the
actual walk started at an arbitrary vertex. -/
theorem empiricalVertexMass_ae_tendsto (G : RootedGraph n) :
    ∀ᵐ x ∂walkTrajectory G, ∀ v : Fin n,
      Tendsto (fun N => empiricalVertexMass x N v) atTop (𝓝 (stationaryVertexMass G v)) := by
  have hr : ∀ᵐ x ∂walkTrajectory G, ∀ v : Fin n,
      Tendsto (fun N => (∑ t ∈ Finset.range N,
        historyResidual G (fun _ _ => 1) (fun _ => v) t x)/(N:ℝ)) atTop (𝓝 0) :=
    ae_all_iff.mpr (fun v => historyResidual_ae_tendsto_zero G (fun _ _ => 1)
      (fun _ => v) (by intros; norm_num))
  filter_upwards [hr] with x hx
  apply tendsto_stationaryVertexMass_of_residual G (empiricalVertexMass x)
  · intro N v
    exact empiricalVertexMass_mem_Icc x N v
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    exact empiricalVertexMass_sum x (by omega)
  · intro v
    have hinv : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hend : Tendsto (fun N : ℕ =>
        ((if x 0 = v then (1:ℝ) else 0)-(if x N = v then (1:ℝ) else 0))/(N:ℝ)) atTop (𝓝 0) := by
      apply Metric.tendsto_atTop.mpr
      intro ε hε
      obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp hinv ε hε
      refine ⟨K,fun N hN => ?_⟩
      rw [Real.dist_eq,sub_zero,div_eq_mul_inv,abs_mul]
      have hbound : |(if x 0 = v then (1:ℝ) else 0)-
          (if x N = v then (1:ℝ) else 0)| ≤ 1 := by
        split_ifs <;> norm_num
      have hh := mul_le_mul_of_nonneg_right hbound (abs_nonneg ((N:ℝ)⁻¹))
      have hbound' : |(if x 0 = v then (1:ℝ) else 0)-
          (if x N = v then (1:ℝ) else 0)| * |(N:ℝ)⁻¹| ≤ |(N:ℝ)⁻¹| := by
        simpa only [one_mul] using hh
      exact hbound'.trans_lt (by simpa [Real.dist_eq] using hK N hN)
    have hh := (hx v).add hend
    simp only [zero_add] at hh
    simpa only [empirical_stationarityResidual_eq] using hh

end GraphReconstruction
