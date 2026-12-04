module

public import GraphReconstruction.ObservationLaw
public import GraphReconstruction.LowerBoundEstimates
import Mathlib.Tactic

/-!
# Comparison of reconstruction errors under biased colouring laws

We connect finite expectations of the colouring to the actual probability
measures on the infinite record, including independent randomization of a
reconstruction rule. The comparison of consecutive graphs is separated
from the proof that their biased measures coincide under switching.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal BigOperators

namespace GraphReconstruction

variable {n : ℕ} [Nontrivial (Fin n)] {m : ℕ+}

abbrev VertexColouring (n : ℕ) (m : ℕ+) := Fin n → Fin (m : ℕ)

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

private theorem weightCoefficient_ne_top (w : VertexColouring n m → ℝ)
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

/-- We compare the two original reconstruction errors when the actual
weighted observation laws agree. The assumptions concern the two finite
colouring densities and their second moments. -/
theorem minimaxErrorFor_ge_of_equal_weightedRecordMeasures
    (G H : RootedGraph n) (hne : G.graph.isoClass ≠ H.graph.isoClass)
    (w z : VertexColouring n m → ℝ)
    (hw : ∀ ξ, 0 ≤ w ξ) (hz : ∀ ξ, 0 ≤ z ξ)
    (hmw : finiteMean w = 1) (hmz : finiteMean z = 1)
    {B : ℝ} (hB : 0 < B)
    (hww : finiteMean (fun ξ => w ξ ^ 2) ≤ B)
    (hzz : finiteMean (fun ξ => z ξ ^ 2) ≤ B)
    (heq : weightedColourRecordMeasure G w = weightedColourRecordMeasure H z) :
    1 / (4 * B) ≤ graphReconstructionRisk n m := by
  classical
  let r₀ : ReconstructionRule n m :=
    ReconstructionRule.deterministic (fun _ => G.graph.isoClass) measurable_const
  letI : Nonempty (ReconstructionRule n m) := ⟨r₀⟩
  unfold graphReconstructionRisk minimaxErrorFor
  refine le_ciInf fun r => ?_
  let F : Set (ColourRecord m × r.Noise) := {p | r.run p ≠ G.graph.isoClass}
  let J : Set (ColourRecord m × r.Noise) := {p | r.run p ≠ H.graph.isoClass}
  have hF : MeasurableSet F := (r.measurable_run (measurableSet_singleton _)).compl
  have hJ : MeasurableSet J := (r.measurable_run (measurableSet_singleton _)).compl
  let f := conditionalRecordEvent G r.noiseLaw F
  let g := conditionalRecordEvent H r.noiseLaw J
  have hf0 (ξ) : 0 ≤ f ξ := measureReal_nonneg
  have hg0 (ξ) : 0 ≤ g ξ := measureReal_nonneg
  have hf1 (ξ) : f ξ ≤ 1 := measureReal_le_one
  have hg1 (ξ) : g ξ ≤ 1 := measureReal_le_one
  let a := finiteMean (fun ξ => w ξ * f ξ)
  let b := finiteMean (fun ξ => z ξ * g ξ)
  have ha : 0 ≤ a := finiteMean_nonneg (fun ξ => mul_nonneg (hw ξ) (hf0 ξ))
  have hb : 0 ≤ b := finiteMean_nonneg (fun ξ => mul_nonneg (hz ξ) (hg0 ξ))
  have ha' : a = ((weightedColourRecordMeasure G w).prod r.noiseLaw).real F :=
    (weightedColourRecordMeasure_real_prod G r.noiseLaw w hw hF).symm
  have hb' : b = ((weightedColourRecordMeasure H z).prod r.noiseLaw).real J :=
    (weightedColourRecordMeasure_real_prod H r.noiseLaw z hz hJ).symm
  letI : IsProbabilityMeasure (weightedColourRecordMeasure G w) :=
    weightedColourRecordMeasure_isProbability G w hw hmw
  have hcover : F ∪ J = Set.univ := by
    ext p
    change (r.run p ≠ G.graph.isoClass ∨ r.run p ≠ H.graph.isoClass) ↔ True
    constructor
    · intro _
      trivial
    · intro _
      by_cases hp : r.run p = G.graph.isoClass
      · exact Or.inr (fun h => hne (hp.symm.trans h))
      · exact Or.inl hp
  have hs : 1 ≤ a+b := by
    rw [ha',hb',← heq]
    calc
      1 = ((weightedColourRecordMeasure G w).prod r.noiseLaw).real (F ∪ J) := by
        rw [hcover]
        simp [measureReal_def]
      _ ≤ _ := measureReal_union_le _ _
  have hpa : a ^ 2 ≤ B * finiteMean f :=
    (finiteMean_density_error_sq_le w f hf0 hf1).trans
      (mul_le_mul_of_nonneg_right hww (finiteMean_nonneg hf0))
  have hpb : b ^ 2 ≤ B * finiteMean g :=
    (finiteMean_density_error_sq_le z g hg0 hg1).trans
      (mul_le_mul_of_nonneg_right hzz (finiteMean_nonneg hg0))
  have hl := max_error_ge_of_biased_errors hB ha hb hs hpa hpb
  have hfg : finiteMean f = r.errorProbability (colourRecordLaw G m) G.graph.isoClass :=
    (errorProbability_eq_finiteMean r G).symm
  have hgg : finiteMean g = r.errorProbability (colourRecordLaw H m) H.graph.isoClass :=
    (errorProbability_eq_finiteMean r H).symm
  rw [hfg,hgg] at hl
  let er : RootedGraph n → ℝ := fun Q => r.errorProbability (colourRecordLaw Q m) Q.graph.isoClass
  have hbounded : BddAbove (Set.range er) := ⟨1, fun _ ⟨Q,hQ⟩ =>
    hQ ▸ (r.errorProbability_mem_Icc (colourRecordLaw Q m) Q.graph.isoClass).2⟩
  exact hl.trans (max_le (le_ciSup hbounded G) (le_ciSup hbounded H))

/-- The total change of the probability of an event, including the same
independent auxiliary randomness, is bounded by the centered second moment. -/
theorem weightedColourRecordMeasure_error_abs_le {N : Type*} [MeasurableSpace N]
    (G : RootedGraph n) (ν : Measure N) [IsProbabilityMeasure ν]
    (w : VertexColouring n m → ℝ) (hw : ∀ ξ, 0 ≤ w ξ)
    {A : Set (ColourRecord m × N)} (hA : MeasurableSet A) :
    |((weightedColourRecordMeasure G w).prod ν).real A -
      ((colourRecordLaw G m : Measure (ColourRecord m)).prod ν).real A| ≤
        Real.sqrt (finiteMean (fun ξ => (w ξ - 1)^2)) := by
  rw [colourRecordLaw_eq_weighted_one G m,
    weightedColourRecordMeasure_real_prod G ν w hw hA,
    weightedColourRecordMeasure_real_prod G ν _ (fun _ => zero_le_one) hA]
  simp only [one_mul]
  exact finiteMean_density_error_abs_le w (conditionalRecordEvent G ν A)
    (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one)

/-- Consecutive graphs with a common weighted observation law satisfy
the event-wise distance bound of Section 3.3, also for randomized rules. -/
theorem colourRecordLaw_prod_event_abs_le_of_equal_weighted {N : Type*}
    [MeasurableSpace N] (G H : RootedGraph n) (ν : Measure N) [IsProbabilityMeasure ν]
    (w z : VertexColouring n m → ℝ) (hw : ∀ ξ, 0 ≤ w ξ) (hz : ∀ ξ, 0 ≤ z ξ)
    (heq : weightedColourRecordMeasure G w = weightedColourRecordMeasure H z)
    {A : Set (ColourRecord m × N)} (hA : MeasurableSet A) :
    |((colourRecordLaw G m : Measure (ColourRecord m)).prod ν).real A -
      ((colourRecordLaw H m : Measure (ColourRecord m)).prod ν).real A| ≤
      Real.sqrt (finiteMean (fun ξ => (w ξ - 1)^2)) +
        Real.sqrt (finiteMean (fun ξ => (z ξ - 1)^2)) := by
  have h₁ := weightedColourRecordMeasure_error_abs_le G ν w hw hA
  have h₂ := weightedColourRecordMeasure_error_abs_le H ν z hz hA
  rw [← heq] at h₂
  let p := ((colourRecordLaw G m : Measure (ColourRecord m)).prod ν).real A
  let q := ((colourRecordLaw H m : Measure (ColourRecord m)).prod ν).real A
  let s := ((weightedColourRecordMeasure G w).prod ν).real A
  change |p-q| ≤ _
  change |s-p| ≤ _ at h₁
  change |s-q| ≤ _ at h₂
  calc
    |p-q| = |(p-s)+(s-q)| := by congr 1; ring
    _ ≤ |p-s| + |s-q| := abs_add_le _ _
    _ ≤ _ := by rw [abs_sub_comm p s]; exact add_le_add h₁ h₂


/-- The corresponding finite-expectation formula without auxiliary randomness. -/
theorem weightedColourRecordMeasure_real (G : RootedGraph n)
    (w : VertexColouring n m → ℝ) (hw : ∀ ξ, 0 ≤ w ξ)
    {A : Set (ColourRecord m)} (hA : MeasurableSet A) :
    (weightedColourRecordMeasure G w).real A =
      finiteMean (fun ξ => w ξ * (fixedColourRecordLaw G ξ).real A) := by
  rw [measureReal_def, weightedColourRecordMeasure_apply G w hA, ENNReal.toReal_sum]
  · unfold finiteMean
    simp_rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (hw _), measureReal_def]
    simp only [mul_assoc, ← Finset.mul_sum, div_eq_mul_inv]
    ring
  · intro ξ _
    exact ENNReal.mul_ne_top (weightCoefficient_ne_top w ξ) (measure_ne_top _ _)


/-- An event-wise distance bound for consecutive probability laws also bounds
the distance from the initial law to each member of the family. -/
theorem abs_sub_le_of_consecutive {L : ℕ} (hL : 0 < L)
    (p : Fin L → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i : ℕ, ∀ hi : i+1 < L,
      |p ⟨i+1,hi⟩ - p ⟨i,by omega⟩| ≤ δ) (i : Fin L) :
    |p i - p ⟨0,hL⟩| ≤ (i.val : ℝ) * δ := by
  have hi (j : ℕ) (hj : j < L) :
      |p ⟨j,hj⟩ - p ⟨0,hL⟩| ≤ (j : ℝ) * δ := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j < L := by omega
      calc
        |p ⟨j+1,hj⟩ - p ⟨0,hL⟩| =
            |(p ⟨j+1,hj⟩ - p ⟨j,hj'⟩) + (p ⟨j,hj'⟩ - p ⟨0,hL⟩)| := by
              congr 1
              ring
        _ ≤ |p ⟨j+1,hj⟩ - p ⟨j,hj'⟩| + |p ⟨j,hj'⟩ - p ⟨0,hL⟩| := abs_add_le _ _
        _ ≤ δ + (j : ℝ) * δ := add_le_add (h j hj) (ih hj')
        _ = _ := by push_cast; ring
  exact hi i.val i.isLt

/-- The many-graph comparison in Section 3.3. For L distinct graph classes
whose consecutive observation laws differ by at most δ on every event
(including independent auxiliary randomness), the minimax error is at
least 1-1/L-Lδ. -/
theorem graphReconstructionRisk_ge_of_consecutive
    {L : ℕ} (hL : 0 < L) (G : Fin L → RootedGraph n)
    (hinj : Function.Injective (fun i => (G i).graph.isoClass))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hclose : ∀ (N : Type) [MeasurableSpace N] (ν : Measure N) [IsProbabilityMeasure ν]
      (i : ℕ) (hi : i+1 < L) (A : Set (ColourRecord m × N)), MeasurableSet A →
        |((colourRecordLaw (G ⟨i+1,hi⟩) m : Measure _).prod ν).real A -
          ((colourRecordLaw (G ⟨i,by omega⟩) m : Measure _).prod ν).real A| ≤ δ) :
    1 - 1/(L:ℝ) - (L:ℝ)*δ ≤ graphReconstructionRisk n m := by
  classical
  let i₀ : Fin L := ⟨0,hL⟩
  let r₀ : ReconstructionRule n m :=
    ReconstructionRule.deterministic (fun _ => (G i₀).graph.isoClass) measurable_const
  letI : Nonempty (ReconstructionRule n m) := ⟨r₀⟩
  unfold graphReconstructionRisk minimaxErrorFor
  refine le_ciInf fun r => ?_
  let E : Fin L → Set (ColourRecord m × r.Noise) :=
    fun i => {p | r.run p = (G i).graph.isoClass}
  let μ : Fin L → Measure (ColourRecord m × r.Noise) :=
    fun i => (colourRecordLaw (G i) m : Measure _).prod r.noiseLaw
  let er : RootedGraph n → ℝ :=
    fun Q => r.errorProbability (colourRecordLaw Q m) Q.graph.isoClass
  let R : ℝ := ⨆ Q, er Q
  have hE (i) : MeasurableSet (E i) := r.measurable_run (measurableSet_singleton _)
  have hdis : Pairwise (Disjoint on E) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hp hp'
    exact hij (hinj (hp.symm.trans hp'))
  have hbdd : BddAbove (Set.range er) :=
    ⟨1, fun _ ⟨Q,hQ⟩ => hQ ▸ (r.errorProbability_mem_Icc
      (colourRecordLaw Q m) Q.graph.isoClass).2⟩
  have hR (i) : er (G i) ≤ R := le_ciSup hbdd _
  have hsucc (i : Fin L) : 1-R ≤ (μ i).real (E i) := by
    letI : IsProbabilityMeasure (μ i) := by dsimp [μ]; infer_instance
    have hc := measureReal_add_measureReal_compl (μ := μ i) (hE i)
    have he : (μ i).real (E i)ᶜ = er (G i) := rfl
    rw [he] at hc
    have hu : (μ i).real Set.univ = 1 := by simp [measureReal_def]
    rw [hu] at hc
    linarith only [hc,hR i]
  have hnear (i : Fin L) : (μ i).real (E i) ≤
      (μ i₀).real (E i) + (L:ℝ)*δ := by
    let p : Fin L → ℝ := fun j => (μ j).real (E i)
    have hc (j : ℕ) (hj : j+1<L) :
        |p ⟨j+1,hj⟩ - p ⟨j,by omega⟩| ≤ δ :=
      hclose r.Noise r.noiseLaw j hj (E i) (hE i)
    have h := (abs_le.mp (abs_sub_le_of_consecutive hL p hδ hc i)).2
    have hcast : (i.val : ℝ) ≤ (L : ℝ) := by exact_mod_cast i.isLt.le
    have hle := mul_le_mul_of_nonneg_right hcast hδ
    change (μ i).real (E i) - (μ i₀).real (E i) ≤ _ at h
    linarith only [h,hle]
  letI : IsProbabilityMeasure (μ i₀) := by dsimp [μ]; infer_instance
  have hsum : (∑ i : Fin L, (μ i₀).real (E i)) ≤ 1 := by
    rw [← measureReal_iUnion_fintype hdis hE]
    exact measureReal_le_one
  have hsum' : (∑ i : Fin L, (μ i).real (E i)) ≤ 1 + (L:ℝ)*((L:ℝ)*δ) := by
    calc
      _ ≤ ∑ i : Fin L, ((μ i₀).real (E i)+(L:ℝ)*δ) :=
        Finset.sum_le_sum (fun i _ => hnear i)
      _ = (∑ i : Fin L, (μ i₀).real (E i)) + (L:ℝ)*((L:ℝ)*δ) := by
        simp [Finset.sum_add_distrib,nsmul_eq_mul]
      _ ≤ _ := by linarith only [hsum]
  have hlow : (L:ℝ)*(1-R) ≤ ∑ i : Fin L, (μ i).real (E i) := by
    calc
      _ = ∑ _i : Fin L, (1-R) := by simp [nsmul_eq_mul, mul_sub]
      _ ≤ _ := Finset.sum_le_sum (fun i _ => hsucc i)
  have hL' : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have hdiv : 1-R ≤ (1+(L:ℝ)*((L:ℝ)*δ))/(L:ℝ) :=
    (le_div_iff₀ hL').mpr (by simpa [mul_comm] using hlow.trans hsum')
  have heq : (1+(L:ℝ)*((L:ℝ)*δ))/(L:ℝ) = 1/(L:ℝ)+(L:ℝ)*δ := by
    field_simp [ne_of_gt hL'] <;> ring
  rw [heq] at hdiv
  change 1-1/(L:ℝ)-(L:ℝ)*δ ≤ R
  linarith only [hdiv]

end GraphReconstruction
