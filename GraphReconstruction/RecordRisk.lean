module

public import GraphReconstruction.ObservationLaw
public import GraphReconstruction.LowerBoundEstimates
public import GraphReconstruction.ReconstructionTypes
import Mathlib.Tactic

/-!
# Record probabilities and reconstruction-error expectations

The common observation-law interface used by both the upper and lower bounds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal BigOperators

namespace GraphReconstruction

variable {n : ℕ} [Nontrivial (Fin n)] {m : ℕ+}

private instance colourNonempty (m : ℕ+) : Nonempty (Fin (m : ℕ)) :=
  ⟨⟨0, m.pos⟩⟩

/-- The observation measure when a nonnegative density w is assigned to
the uniform law on colourings. The conditional walk law is unchanged. -/
noncomputable def weightedColourRecordMeasure (G : RootedGraph n)
    (w : VertexColouring n m → ℝ) : Measure (ColourRecord m) :=
  Measure.sum (fun ξ : VertexColouring n m =>
    ((Fintype.card (VertexColouring n m) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (w ξ)) •
      fixedColourRecordLaw G ξ)

theorem weightedColourRecordMeasure_apply (G : RootedGraph n)
    (w : VertexColouring n m → ℝ) {A : Set (ColourRecord m)} (hA : MeasurableSet A) :
    weightedColourRecordMeasure G w A =
      ∑ ξ : VertexColouring n m,
        ((Fintype.card (VertexColouring n m) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (w ξ)) *
          fixedColourRecordLaw G ξ A := by
  rw [weightedColourRecordMeasure, Measure.sum_apply _ hA, tsum_fintype]
  rfl

/-- The finite size-biasing coefficient is never infinite. -/
theorem weightCoefficient_ne_top (w : VertexColouring n m → ℝ)
    (ξ : VertexColouring n m) :
    (Fintype.card (VertexColouring n m) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (w ξ) ≠ ∞ := by
  apply ENNReal.mul_ne_top
  · rw [ENNReal.inv_ne_top]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (VertexColouring n m) ≠ 0)
  · exact ENNReal.ofReal_ne_top

/-- The original observation law is exactly the weighted law for density one. -/
theorem colourRecordLaw_eq_weighted_one (G : RootedGraph n) (m : ℕ+) :
    (colourRecordLaw G m : Measure (ColourRecord m)) =
      weightedColourRecordMeasure G (fun _ : VertexColouring n m => 1) := by
  classical
  ext A hA
  rw [colourRecordLaw_mixture G m hA, weightedColourRecordMeasure_apply _ _ hA,
    lintegral_fintype]
  apply Finset.sum_congr rfl
  intro ξ _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ξ),
    PMF.uniformOfFintype_apply, ENNReal.ofReal_one, mul_one, mul_comm]

/-- The weighted mixture has total mass one if the density is nonnegative
and has mean one. -/
theorem weightedColourRecordMeasure_isProbability (G : RootedGraph n)
    (w : VertexColouring n m → ℝ) (hw : ∀ ξ, 0 ≤ w ξ) (hmean : finiteMean w = 1) :
    IsProbabilityMeasure (weightedColourRecordMeasure G w) := by
  constructor
  rw [weightedColourRecordMeasure_apply G w MeasurableSet.univ]
  simp only [measure_univ, mul_one]
  have hfinite : (∑ ξ : VertexColouring n m,
      (Fintype.card (VertexColouring n m) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (w ξ)) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr (fun ξ _ => weightCoefficient_ne_top w ξ)
  apply (ENNReal.toReal_eq_toReal_iff' hfinite ENNReal.one_ne_top).mp
  rw [ENNReal.toReal_sum (fun ξ _ => weightCoefficient_ne_top w ξ)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (hw _), ENNReal.toReal_one]
  rw [← Finset.mul_sum, mul_comm, ← div_eq_mul_inv]
  exact hmean

/-- Probability of an event in the record and the auxiliary randomness,
conditional on the colouring. -/
noncomputable def conditionalRecordEvent {N : Type*} [MeasurableSpace N]
    (G : RootedGraph n) (ν : Measure N)
    (A : Set (ColourRecord m × N)) (ξ : VertexColouring n m) : ℝ :=
  ((fixedColourRecordLaw G ξ).prod ν).real A

/-- The actual product observation measure obeys the finite expectation
formula, for every measurable event and every nonnegative density. -/
theorem weightedColourRecordMeasure_real_prod {N : Type*} [MeasurableSpace N]
    (G : RootedGraph n) (ν : Measure N) [IsProbabilityMeasure ν]
    (w : VertexColouring n m → ℝ) (hw : ∀ ξ, 0 ≤ w ξ)
    {A : Set (ColourRecord m × N)} (hA : MeasurableSet A) :
    ((weightedColourRecordMeasure G w).prod ν).real A =
      finiteMean (fun ξ => w ξ * conditionalRecordEvent G ν A ξ) := by
  classical
  unfold weightedColourRecordMeasure
  rw [Measure.prod_sum_left]
  simp_rw [Measure.prod_smul_left]
  rw [measureReal_def, Measure.sum_apply _ hA, tsum_fintype]
  have hfinite (ξ : VertexColouring n m) :
      (((Fintype.card (VertexColouring n m) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (w ξ)) •
        ((fixedColourRecordLaw G ξ).prod ν)) A ≠ ∞ := by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top (weightCoefficient_ne_top w ξ) (measure_ne_top _ _)
  rw [ENNReal.toReal_sum (fun ξ _ => hfinite ξ)]
  unfold finiteMean conditionalRecordEvent
  simp_rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (hw _), measureReal_def]
  simp only [mul_assoc, ← Finset.mul_sum, div_eq_mul_inv]
  ring

/-- The observation error of an arbitrary rule, expressed as the uniform
mean of its conditional error given the colouring. -/
theorem errorProbability_eq_finiteMean
    (r : ReconstructionRule n m) (G : RootedGraph n) :
    r.errorProbability (colourRecordLaw G m) G.graph.isoClass =
      finiteMean (conditionalRecordEvent G r.noiseLaw
        {p | r.run p ≠ G.graph.isoClass}) := by
  have hA : MeasurableSet {p | r.run p ≠ G.graph.isoClass} :=
    (r.measurable_run (measurableSet_singleton _)).compl
  unfold ReconstructionRule.errorProbability
  rw [colourRecordLaw_eq_weighted_one G m,
    weightedColourRecordMeasure_real_prod G r.noiseLaw _ (fun _ => zero_le_one) hA]
  simp only [one_mul]

end GraphReconstruction
