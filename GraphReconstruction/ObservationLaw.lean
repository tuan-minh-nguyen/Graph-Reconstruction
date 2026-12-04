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
open scoped ENNReal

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
      if G.graph.val.Adj v w then ((walkNeighbours G v).card : ℝ≥0∞)⁻¹ else 0 := by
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
  exact Kernel.traj_map_frestrictLe_apply (walkHistoryStep G) 0 t (fun _ => G.root)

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
  (jointColourWalkLaw G m).map (measurable_colourRecordMap (n := n) m).aemeasurable

theorem colourRecordLaw_apply (G : RootedGraph n) (m : ℕ+)
    {A : Set (ColourRecord m)} (hA : MeasurableSet A) :
    (colourRecordLaw G m : Measure (ColourRecord m)) A =
      (jointColourWalkLaw G m : Measure _) (colourRecordMap m ⁻¹' A) := by
  exact ProbabilityMeasure.map_apply' _ (measurable_colourRecordMap (n := n) m).aemeasurable hA

/-- The minimax error for the actual coloured-walk model, rather than an
arbitrary family of observation laws. -/
noncomputable def graphReconstructionRisk (n : ℕ) [Nontrivial (Fin n)] (m : ℕ+) : ℝ :=
  minimaxErrorFor (fun G : RootedGraph n => colourRecordLaw G m)

theorem graphReconstructionRisk_mem_Icc [Nonempty (RootedGraph n)] (m : ℕ+) :
    graphReconstructionRisk n m ∈ Set.Icc (0 : ℝ) 1 :=
  minimaxErrorFor_mem_Icc _

end GraphReconstruction
