module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.PNat.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

/-! The observation space, isomorphism classes of connected graphs, and minimax
error with independent auxiliary randomness, as in Definition 1. -/

@[expose] public section

namespace GraphReconstruction

open MeasureTheory

/-- The infinite sequence of observed colours. -/
abbrev ColourRecord (m : ℕ+) := ℕ → Fin (m : ℕ)

abbrev ConnectedGraph (n : ℕ) := {G : SimpleGraph (Fin n) // G.Connected}

/-- A connected graph together with the starting vertex of the walk. -/
structure RootedGraph (n : ℕ) where
  graph : ConnectedGraph n
  root : Fin n

def graphIsoSetoid (n : ℕ) : Setoid (ConnectedGraph n) where
  r G H := Nonempty (G.val ≃g H.val)
  iseqv := ⟨fun _ ↦ ⟨SimpleGraph.Iso.refl⟩, fun ⟨f⟩ ↦ ⟨f.symm⟩,
    fun ⟨f⟩ ⟨g⟩ ↦ ⟨f.trans g⟩⟩

/-- The possible outputs of a reconstruction rule. -/
def GraphClass (n : ℕ) := Quotient (graphIsoSetoid n)

def ConnectedGraph.isoClass {n : ℕ} (G : ConnectedGraph n) : GraphClass n :=
  Quotient.mk (graphIsoSetoid n) G

theorem isoClass_eq_iff {n : ℕ} {G H : ConnectedGraph n} :
    G.isoClass = H.isoClass ↔ Nonempty (G.val ≃g H.val) := Quotient.eq

instance (n : ℕ) : MeasurableSpace (GraphClass n) := ⊤

instance (n : ℕ) : DiscreteMeasurableSpace (GraphClass n) :=
  ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩

/-- A measurable rule with independent auxiliary randomness. -/
structure ReconstructionRule (n : ℕ) (m : ℕ+) where
  Noise : Type
  [noiseMeasurableSpace : MeasurableSpace Noise]
  noiseLaw : Measure Noise
  [noiseProbability : IsProbabilityMeasure noiseLaw]
  run : ColourRecord m × Noise → GraphClass n
  measurable_run : Measurable run

attribute [instance] ReconstructionRule.noiseMeasurableSpace ReconstructionRule.noiseProbability

namespace ReconstructionRule

/-- Regard a deterministic measurable rule as a rule with independent trivial randomness. -/
noncomputable def deterministic {n : ℕ} {m : ℕ+}
    (f : ColourRecord m → GraphClass n) (hf : Measurable f) : ReconstructionRule n m where
  Noise := Unit
  noiseLaw := Measure.dirac ()
  run p := f p.1
  measurable_run := hf.comp measurable_fst

/-- The probability of an incorrect output. -/
noncomputable def errorProbability {n : ℕ} {m : ℕ+} (rule : ReconstructionRule n m)
    (observation : ProbabilityMeasure (ColourRecord m)) (target : GraphClass n) : ℝ :=
  ((observation : Measure (ColourRecord m)).prod rule.noiseLaw).real
    {p | rule.run p ≠ target}

theorem errorProbability_mem_Icc {n : ℕ} {m : ℕ+} (rule : ReconstructionRule n m)
    (observation : ProbabilityMeasure (ColourRecord m)) (target : GraphClass n) :
    rule.errorProbability observation target ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Two different target graphs cannot both be recovered under the same observation. -/
theorem mass_le_add_errorProbability_of_le {n : ℕ} {m : ℕ+}
    (rule : ReconstructionRule n m) {μ₁ μ₂ : ProbabilityMeasure (ColourRecord m)}
    {G₁ G₂ : GraphClass n} (hne : G₁ ≠ G₂) (ν : Measure (ColourRecord m))
    (h₁ : ν ≤ (μ₁ : Measure _)) (h₂ : ν ≤ (μ₂ : Measure _)) :
    ν.real Set.univ ≤ rule.errorProbability μ₁ G₁ + rule.errorProbability μ₂ G₂ := by
  let F₁ : Set (ColourRecord m × rule.Noise) := {p | rule.run p ≠ G₁}
  let F₂ : Set (ColourRecord m × rule.Noise) := {p | rule.run p ≠ G₂}
  have hcover : F₁ ∪ F₂ = Set.univ := by
    ext p
    change (rule.run p ≠ G₁ ∨ rule.run p ≠ G₂) ↔ True
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    by_cases h : rule.run p = G₁
    · exact Or.inr (fun h' ↦ hne (h.symm.trans h'))
    · exact Or.inl h
  have hmass : (ν.prod rule.noiseLaw).real Set.univ = ν.real Set.univ := by
    rw [Measure.real, Measure.real, Measure.prod_apply MeasurableSet.univ]
    simp
  calc
    ν.real Set.univ = (ν.prod rule.noiseLaw).real (F₁ ∪ F₂) := by rw [hcover, hmass]
    _ ≤ (ν.prod rule.noiseLaw).real F₁ + (ν.prod rule.noiseLaw).real F₂ :=
      measureReal_union_le _ _
    _ ≤ _ := add_le_add
      (ENNReal.toReal_mono (measure_ne_top _ _) (Measure.prod_mono h₁ le_rfl F₁))
      (ENNReal.toReal_mono (measure_ne_top _ _) (Measure.prod_mono h₂ le_rfl F₂))

end ReconstructionRule

/-- The infimum over rules of the worst error over graphs and starting vertices. -/
noncomputable def minimaxErrorFor {n : ℕ} {m : ℕ+}
    (observation : RootedGraph n → ProbabilityMeasure (ColourRecord m)) : ℝ :=
  ⨅ rule : ReconstructionRule n m, ⨆ G : RootedGraph n,
    rule.errorProbability (observation G) G.graph.isoClass

theorem minimaxErrorFor_mem_Icc {n : ℕ} {m : ℕ+} [Nonempty (RootedGraph n)]
    (observation : RootedGraph n → ProbabilityMeasure (ColourRecord m)) :
    minimaxErrorFor observation ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨G⟩ := ‹Nonempty (RootedGraph n)›
  let rule : ReconstructionRule n m :=
    ReconstructionRule.deterministic (fun _ ↦ G.graph.isoClass) measurable_const
  let _ : Nonempty (ReconstructionRule n m) := ⟨rule⟩
  have le_one (r : ReconstructionRule n m) :
      (⨆ H : RootedGraph n, r.errorProbability (observation H) H.graph.isoClass) ≤ 1 :=
    ciSup_le fun H ↦ (r.errorProbability_mem_Icc (observation H) H.graph.isoClass).2
  have zero_le (r : ReconstructionRule n m) :
      0 ≤ ⨆ H : RootedGraph n, r.errorProbability (observation H) H.graph.isoClass := by
    apply le_ciSup_of_le (c := G)
    · exact ⟨1, fun _ ⟨H, hH⟩ ↦ hH ▸
        (r.errorProbability_mem_Icc (observation H) H.graph.isoClass).2⟩
    · exact (r.errorProbability_mem_Icc (observation G) G.graph.isoClass).1
  exact ⟨le_ciInf zero_le, ciInf_le_of_le ⟨0, fun _ ⟨r, hr⟩ ↦ hr ▸ zero_le r⟩ rule (le_one rule)⟩

/-- A common measure dominated by two observation laws bounds the minimax error from below. -/
theorem half_mass_le_minimaxErrorFor {n : ℕ} {m : ℕ+}
    (observation : RootedGraph n → ProbabilityMeasure (ColourRecord m))
    (G H : RootedGraph n) (hne : G.graph.isoClass ≠ H.graph.isoClass)
    (ν : Measure (ColourRecord m)) (hG : ν ≤ (observation G : Measure _))
    (hH : ν ≤ (observation H : Measure _)) :
    ν.real Set.univ / 2 ≤ minimaxErrorFor observation := by
  let rule : ReconstructionRule n m :=
    ReconstructionRule.deterministic (fun _ ↦ G.graph.isoClass) measurable_const
  let _ : Nonempty (ReconstructionRule n m) := ⟨rule⟩
  refine le_ciInf fun r ↦ ?_
  let f : RootedGraph n → ℝ := fun g ↦ r.errorProbability (observation g) g.graph.isoClass
  have hbounded : BddAbove (Set.range f) :=
    ⟨1, fun _ ⟨g, hg⟩ ↦ hg ▸ (r.errorProbability_mem_Icc (observation g) g.graph.isoClass).2⟩
  have h₁ := le_ciSup hbounded G
  have h₂ := le_ciSup hbounded H
  have hs : ν.real Set.univ ≤ f G + f H :=
    r.mass_le_add_errorProbability_of_le hne ν hG hH
  change ν.real Set.univ / 2 ≤ ⨆ g, f g
  linarith

end GraphReconstruction
