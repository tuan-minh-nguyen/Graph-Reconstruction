module

public import GraphReconstruction.Risk
public import GraphReconstruction.Colouring
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Tactic

/-!
# The probability law of the colour record

We construct the simple random walk using Mathlib's Ionescu--Tulcea theorem
and take the product with the uniform law on vertex colourings. The observation
law in Definition 1 is the image under the colour-record map.
The formula for restrictions of the trajectory to a finite initial interval is
the starting point for identifying the finite word probabilities in Section 3.2.
-/

@[expose] public section

open Finset Function MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace GraphReconstruction

variable {n : ℕ} [Nontrivial (Fin n)]

/-- The neighbours of a vertex of a finite connected graph. -/
noncomputable def walkNeighbours (G : RootedGraph n) (v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (G.graph.val.Adj v)

@[simp] theorem mem_walkNeighbours (G : RootedGraph n) (v w : Fin n) :
    w ∈ walkNeighbours G v ↔ G.graph.val.Adj v w := by
  classical
  simp [walkNeighbours]

theorem walkNeighbours_nonempty (G : RootedGraph n) (v : Fin n) :
    (walkNeighbours G v).Nonempty := by
  obtain ⟨w, hw⟩ := G.graph.property.preconnected.exists_adj_of_nontrivial v
  exact ⟨w, (mem_walkNeighbours G v w).2 hw⟩

/-- The uniform distribution on the neighbours of the current vertex. -/
noncomputable def walkStepMeasure (G : RootedGraph n) (v : Fin n) : Measure (Fin n) :=
  (PMF.uniformOfFinset (walkNeighbours G v) (walkNeighbours_nonempty G v)).toMeasure

instance walkStepMeasure_isProbability (G : RootedGraph n) (v : Fin n) :
    IsProbabilityMeasure (walkStepMeasure G v) := by
  unfold walkStepMeasure
  infer_instance

/-- The transition probability is the reciprocal of the degree on each incident edge. -/
theorem walkStepMeasure_singleton (G : RootedGraph n) (v w : Fin n) :
    walkStepMeasure G v {w} =
      @ite ℝ≥0∞ (G.graph.val.Adj v w) (Classical.propDecidable _) 
        ((walkNeighbours G v).card : ℝ≥0∞)⁻¹ 0 := by
  classical
  unfold walkStepMeasure
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton w),
    PMF.uniformOfFinset_apply]
  simp only [mem_walkNeighbours]

noncomputable def walkStep (G : RootedGraph n) : Kernel (Fin n) (Fin n) :=
  Kernel.ofFunOfCountable (walkStepMeasure G)

@[simp] theorem walkStep_apply (G : RootedGraph n) (v : Fin n) :
    walkStep G v = walkStepMeasure G v := rfl

instance walkStep_isMarkov (G : RootedGraph n) : IsMarkovKernel (walkStep G) :=
  ⟨fun v => by rw [walkStep_apply]; infer_instance⟩

/-- The next step depends on the position at the last time in the given finite path. -/
noncomputable def walkHistoryStep (G : RootedGraph n) (t : ℕ) :
    Kernel ((i : Finset.Iic t) → Fin n) (Fin n) :=
  (walkStep G).comap (fun x => x ⟨t, by simp⟩) (measurable_pi_apply _)

instance walkHistoryStep_isMarkov (G : RootedGraph n) (t : ℕ) :
    IsMarkovKernel (walkHistoryStep G t) := by
  unfold walkHistoryStep
  infer_instance

theorem walkHistoryStep_apply (G : RootedGraph n) (t : ℕ)
    (x : (i : Finset.Iic t) → Fin n) :
    walkHistoryStep G t x = walkStepMeasure G (x ⟨t, by simp⟩) := rfl

/-- The probability law on infinite paths of the walk started at G.root. -/
noncomputable def walkTrajectory (G : RootedGraph n) : Measure (ℕ → Fin n) :=
  Kernel.traj (X := fun _ : ℕ => Fin n) (walkHistoryStep G) 0 (fun _ => G.root)

instance walkTrajectory_isProbability (G : RootedGraph n) :
    IsProbabilityMeasure (walkTrajectory G) := by
  unfold walkTrajectory
  infer_instance

/-- Restriction to times 0,...,t agrees with the finite iterated transition law. -/
theorem walkTrajectory_prefix (G : RootedGraph n) (t : ℕ) :
    (walkTrajectory G).map (frestrictLe t) =
      Kernel.partialTraj (X := fun _ : ℕ => Fin n) (walkHistoryStep G) 0 t
        (fun _ => G.root) := by
  unfold walkTrajectory
  exact Kernel.traj_map_frestrictLe_apply (X := fun _ : ℕ => Fin n)
    (κ := walkHistoryStep G) 0 t (fun _ => G.root)

/-- The uniform law on colourings, independent of the walk. -/
noncomputable def jointColourWalkLaw (G : RootedGraph n) (m : ℕ+) :
    ProbabilityMeasure ((Fin n → Fin (m : ℕ)) × (ℕ → Fin n)) := by
  letI : Nonempty (Fin (m : ℕ)) := ⟨⟨0, m.pos⟩⟩
  exact ⟨(PMF.uniformOfFintype (Fin n → Fin (m : ℕ))).toMeasure.prod
    (walkTrajectory G), by infer_instance⟩

/-- The observed colour at time j is the colour of the visited vertex. -/
def colourRecordMap (m : ℕ+)
    (p : (Fin n → Fin (m : ℕ)) × (ℕ → Fin n)) : ColourRecord m :=
  fun j => p.1 (p.2 j)

theorem measurable_colourRecordMap (m : ℕ+) :
    Measurable (colourRecordMap (n := n) m) := by
  apply measurable_pi_lambda
  intro j
  exact (measurable_of_countable
    (fun q : (Fin n → Fin (m : ℕ)) × Fin n => q.1 q.2)).comp
    (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))

/-- The actual observation law for the model in Definition 1. -/
noncomputable def colourRecordLaw (G : RootedGraph n) (m : ℕ+) :
    ProbabilityMeasure (ColourRecord m) :=
  ProbabilityMeasure.map (jointColourWalkLaw G m)
    (measurable_colourRecordMap (n := n) m).aemeasurable

theorem colourRecordLaw_apply (G : RootedGraph n) (m : ℕ+)
    {A : Set (ColourRecord m)} (hA : MeasurableSet A) :
    (colourRecordLaw G m : Measure (ColourRecord m)) A =
      (jointColourWalkLaw G m : Measure ((Fin n → Fin (m : ℕ)) × (ℕ → Fin n)))
        (colourRecordMap (n := n) m ⁻¹' A) := by
  exact ProbabilityMeasure.map_apply' _ (measurable_colourRecordMap (n := n) m).aemeasurable hA

/-- The minimax error for the actual coloured-walk model, rather than an
arbitrary family of observation laws. -/
noncomputable def graphReconstructionRisk (n : ℕ) [Nontrivial (Fin n)] (m : ℕ+) : ℝ :=
  minimaxErrorFor (fun G : RootedGraph n => colourRecordLaw G m)

theorem graphReconstructionRisk_mem_Icc [Nonempty (RootedGraph n)] (m : ℕ+) :
    graphReconstructionRisk n m ∈ Set.Icc (0 : ℝ) 1 :=
  minimaxErrorFor_mem_Icc _


/-- The colour record for a fixed colouring. -/
def fixedColourMap {C : Type*} (ξ : Fin n → C) (x : ℕ → Fin n) : ℕ → C :=
  fun j => ξ (x j)

theorem measurable_fixedColourMap {C : Type*} [MeasurableSpace C]
    (ξ : Fin n → C) : Measurable (fixedColourMap ξ) := by
  apply measurable_pi_lambda
  intro j
  exact (measurable_of_countable ξ).comp (measurable_pi_apply j)

/-- The law of the observed sequence conditional on a fixed colouring. -/
noncomputable def fixedColourRecordLaw {C : Type*} [MeasurableSpace C]
    (G : RootedGraph n) (ξ : Fin n → C) : Measure (ℕ → C) :=
  (walkTrajectory G).map (fixedColourMap ξ)

instance fixedColourRecordLaw_isProbability {C : Type*} [MeasurableSpace C]
    (G : RootedGraph n) (ξ : Fin n → C) :
    IsProbabilityMeasure (fixedColourRecordLaw G ξ) :=
  Measure.isProbabilityMeasure_map (measurable_fixedColourMap ξ).aemeasurable

/-- The map applying a fixed colouring to a finite path. -/
def colourPrefixMap {C : Type*} (ξ : Fin n → C) (t : ℕ)
    (x : (i : Finset.Iic t) → Fin n) : (i : Finset.Iic t) → C :=
  fun j => ξ (x j)

theorem measurable_colourPrefixMap {C : Type*} [MeasurableSpace C]
    (ξ : Fin n → C) (t : ℕ) : Measurable (colourPrefixMap ξ t) := by
  apply measurable_pi_lambda
  intro j
  exact (measurable_of_countable ξ).comp (measurable_pi_apply j)

/-- The law of every finite initial colour record is the image of the finite
iterated transition law under the map applying the fixed colouring. -/
theorem fixedColourRecordLaw_prefix {C : Type*} [MeasurableSpace C]
    (G : RootedGraph n) (ξ : Fin n → C) (t : ℕ) :
    (fixedColourRecordLaw G ξ).map (frestrictLe t) =
      (Kernel.partialTraj (X := fun _ : ℕ => Fin n) (walkHistoryStep G) 0 t
        (fun _ => G.root)).map (colourPrefixMap ξ t) := by
  unfold fixedColourRecordLaw
  rw [Measure.map_map (measurable_frestrictLe t) (measurable_fixedColourMap ξ)]
  have hcomp : (frestrictLe t) ∘ fixedColourMap ξ =
      colourPrefixMap ξ t ∘ (frestrictLe t) := rfl
  rw [hcomp, ← Measure.map_map (measurable_colourPrefixMap ξ t)
    (measurable_frestrictLe t), walkTrajectory_prefix]

/-- Independence of the colouring and the walk gives the mixture identity
for the distribution of the observed infinite record. -/
theorem colourRecordLaw_mixture (G : RootedGraph n) (m : ℕ+)
    [Nonempty (Fin (m : ℕ))] {A : Set (ColourRecord m)} (hA : MeasurableSet A) :
    (colourRecordLaw G m : Measure (ColourRecord m)) A =
      ∫⁻ ξ, fixedColourRecordLaw G ξ A
        ∂((PMF.uniformOfFintype (Fin n → Fin (m : ℕ))).toMeasure) := by
  classical
  rw [colourRecordLaw_apply G m hA]
  change ((PMF.uniformOfFintype (Fin n → Fin (m : ℕ))).toMeasure.prod
    (walkTrajectory G)) (colourRecordMap m ⁻¹' A) = _
  rw [Measure.prod_apply ((measurable_colourRecordMap m) hA)]
  apply lintegral_congr_ae
  filter_upwards [] with ξ
  rw [fixedColourRecordLaw, Measure.map_apply (measurable_fixedColourMap ξ) hA]
  rfl

/-- Two finite measures on sequences agree if their restrictions to all
finite initial intervals agree. This is the uniqueness step for the
switching comparison in Section 3.2. -/
theorem measure_eq_of_all_prefixes {C : Type*} [MeasurableSpace C]
    (μ ν : Measure (ℕ → C)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ t : ℕ, μ.map (frestrictLe t) = ν.map (frestrictLe t)) : μ = ν := by
  let P : (I : Finset ℕ) → Measure ((j : I) → C) := fun I => μ.map I.restrict
  have hμ : IsProjectiveLimit μ P := fun _ => rfl
  have hν : IsProjectiveLimit ν P := by
    intro I
    let t := I.sup id
    have hI : I ⊆ Finset.Iic t := I.subset_Iic_sup_id
    have hm : Measurable (Finset.restrict₂ (π := fun _ => C) hI :
        ((j : Finset.Iic t) → C) → ((j : I) → C)) :=
      measurable_pi_lambda _ (fun j => measurable_pi_apply
        (⟨j.1, hI j.2⟩ : Finset.Iic t))
    have heq : (I.restrict (π := fun _ : ℕ => C)) =
        (Finset.restrict₂ (π := fun _ : ℕ => C) hI :
          ((j : Finset.Iic t) → C) → ((j : I) → C)) ∘
            frestrictLe (π := fun _ : ℕ => C) t :=
      (Finset.restrict₂_comp_restrict (π := fun _ : ℕ => C) hI).symm
    change ν.map I.restrict = μ.map I.restrict
    simp only [heq, ← Measure.map_map hm
      (measurable_frestrictLe (X := fun _ : ℕ => C) t), h t]
  letI (I : Finset ℕ) : IsFiniteMeasure (P I) := by
    dsimp [P]
    infer_instance
  exact hμ.unique hν

/-- For a finite colour set, equality of the probabilities of all individual
finite initial words suffices for equality of the entire record laws. -/
theorem measure_eq_of_prefix_singletons {C : Type*} [Fintype C]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    (μ ν : Measure (ℕ → C)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (t : ℕ) (x : (j : Finset.Iic t) → C),
      μ (frestrictLe t ⁻¹' {x}) = ν (frestrictLe t ⁻¹' {x})) : μ = ν := by
  apply measure_eq_of_all_prefixes μ ν
  intro t
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply (measurable_frestrictLe t) (measurableSet_singleton x),
    Measure.map_apply (measurable_frestrictLe t) (measurableSet_singleton x)]
  exact h t x


/-- The probability of a specified initial path of length zero. -/
theorem walkTrajectory_prefix_zero (G : RootedGraph n)
    (x : (i : Finset.Iic 0) → Fin n) :
    (walkTrajectory G).map (frestrictLe 0) {x} =
      if x = (fun _ => G.root) then 1 else 0 := by
  classical
  rw [walkTrajectory_prefix, Kernel.partialTraj_self, Kernel.id_apply]
  simp [Measure.dirac_apply, Set.indicator, eq_comm]

/-- The probability of an initial path of length t+1 is the probability of
its restriction to 0,...,t multiplied by the one-step transition probability. -/
theorem walkTrajectory_prefix_succ (G : RootedGraph n) (t : ℕ)
    (x : (i : Finset.Iic (t + 1)) → Fin n) :
    (walkTrajectory G).map (frestrictLe (t + 1)) {x} =
      (walkTrajectory G).map (frestrictLe t)
        ({Finset.restrict₂ (π := fun _ : ℕ => Fin n)
          (Finset.Iic_subset_Iic.2 (Nat.le_succ t)) x} :
          Set ((i : Finset.Iic t) → Fin n)) *
      walkStepMeasure G (x ⟨t, by simp⟩) {x ⟨t + 1, by simp⟩} := by
  classical
  let r : (i : Finset.Iic t) → Fin n :=
    Finset.restrict₂ (π := fun _ : ℕ => Fin n)
      (Finset.Iic_subset_Iic.2 (Nat.le_succ t)) x
  let v : Fin n := x ⟨t + 1, by simp⟩
  let μ := (walkTrajectory G).map (frestrictLe t)
  let f : (ℕ → Fin n) → (((i : Finset.Iic t) → Fin n) × Fin n) :=
    fun y => (frestrictLe t y, y (t + 1))
  have hf : Measurable f :=
    (measurable_frestrictLe t).prodMk (measurable_pi_apply (t + 1))
  have hcomp : μ ⊗ₘ walkHistoryStep G t = (walkTrajectory G).map f := by
    dsimp [μ, walkTrajectory, f]
    rw [Kernel.traj_map_frestrictLe_apply]
    exact Kernel.partialTraj_compProd_eq_map_traj (X := fun _ : ℕ => Fin n)
      (κ := walkHistoryStep G) (a := 0) (b := t) (Nat.zero_le t)
      (x₀ := fun _ => G.root)
  have hpre : frestrictLe (t + 1) ⁻¹' ({x} : Set ((i : Finset.Iic (t + 1)) → Fin n)) =
      f ⁻¹' (({r} : Set ((i : Finset.Iic t) → Fin n)) ×ˢ ({v} : Set (Fin n))) := by
    ext y
    change frestrictLe (t + 1) y = x ↔ frestrictLe t y = r ∧ y (t + 1) = v
    constructor
    · intro he
      constructor
      · funext i
        exact congrFun he ⟨i.val, Finset.mem_Iic.mpr
          ((Finset.mem_Iic.mp i.property).trans (Nat.le_succ t))⟩
      · exact congrFun he ⟨t + 1, by simp⟩
    · rintro ⟨h₁, h₂⟩
      funext i
      have hi : i.val ≤ t + 1 := Finset.mem_Iic.mp i.property
      by_cases ht : i.val ≤ t
      · exact congrFun h₁ ⟨i.val, Finset.mem_Iic.mpr ht⟩
      · have hidx : i = (⟨t + 1, by simp⟩ : Finset.Iic (t + 1)) :=
          Subtype.ext (show i.val = t + 1 by omega)
        rw [hidx]
        exact h₂
  change (walkTrajectory G).map (frestrictLe (t + 1)) {x} =
    μ {r} * walkStepMeasure G (x ⟨t, by simp⟩) {v}
  rw [Measure.map_apply (measurable_frestrictLe (t + 1)) (measurableSet_singleton x),
    hpre, ← Measure.map_apply hf ((measurableSet_singleton r).prod (measurableSet_singleton v)),
    ← hcomp, Measure.compProd_apply_prod (measurableSet_singleton r) (measurableSet_singleton v),
    lintegral_singleton, walkHistoryStep_apply]
  change walkStepMeasure G (x ⟨t, by simp⟩) {v} * μ {r} =
    μ {r} * walkStepMeasure G (x ⟨t, by simp⟩) {v}
  exact mul_comm _ _

/-- The probability of a finite colour word for a fixed colouring is obtained
by summing the probabilities of all compatible finite paths. -/
theorem fixedColourRecordLaw_prefix_sum {C : Type*} [MeasurableSpace C]
    [MeasurableSingletonClass C] [DecidableEq C] (G : RootedGraph n) (ξ : Fin n → C)
    (t : ℕ) (a : (i : Finset.Iic t) → C) :
    (fixedColourRecordLaw G ξ).map (frestrictLe t) {a} =
      ∑ x : (i : Finset.Iic t) → Fin n,
        if colourPrefixMap ξ t x = a then
          (walkTrajectory G).map (frestrictLe t) {x}
        else 0 := by
  classical
  rw [fixedColourRecordLaw_prefix, ← walkTrajectory_prefix,
    Measure.map_apply (measurable_colourPrefixMap ξ t) (measurableSet_singleton a)]
  let μ := (walkTrajectory G).map (frestrictLe t)
  let A := colourPrefixMap ξ t ⁻¹' ({a} : Set ((i : Finset.Iic t) → C))
  have hA : MeasurableSet A := (measurable_colourPrefixMap ξ t) (measurableSet_singleton a)
  change μ A = _
  rw [← lintegral_indicator_one hA, lintegral_fintype]
  apply Finset.sum_congr rfl
  intro x _
  change A.indicator (fun _ => (1 : ℝ≥0∞)) x * μ {x} = _
  by_cases hx : colourPrefixMap ξ t x = a
  · have hx' : x ∈ A := hx
    simp [Set.indicator_of_mem hx', hx, μ]
  · have hx' : x ∉ A := hx
    simp [Set.indicator_of_notMem hx', hx]

end GraphReconstruction
