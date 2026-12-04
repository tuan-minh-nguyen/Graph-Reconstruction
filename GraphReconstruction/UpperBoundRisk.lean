module

public import GraphReconstruction.ErgodicWords
public import GraphReconstruction.ColouringConditions
public import GraphReconstruction.RecordRisk
import Mathlib.Tactic

/-!
# The measurable reconstruction rule

We prove the probabilistic part of the upper bound, conditional on
the deterministic assertion of Proposition 2.2. The rule compares
the limits of the observed word frequencies with all good-coloured
graphs on the prescribed finite vertex set. The ergodic theorem is
applied under the actual conditional observation measure, and we
average over the independent uniform colouring.

The remaining premise is precisely the graph-isomorphism conclusion
of Proposition 2.2, not an assumption about an estimator or the
minimax error.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

namespace GraphReconstruction

variable {n : ℕ} [Nontrivial (Fin n)] {m : ℕ+}

private theorem finite_rootedGraphs (n : ℕ) : Finite (RootedGraph n) := by
  classical
  let f : RootedGraph n → Fin n × (Fin n → Fin n → Bool) :=
    fun G => (G.root,fun u v => decide (G.graph.val.Adj u v))
  apply Finite.of_injective f
  intro G H h
  have hr : G.root=H.root := congrArg Prod.fst h
  have hg : G.graph=H.graph := by
    apply Subtype.ext
    ext u v
    have hb := congrFun (congrFun (congrArg Prod.snd h) u) v
    change decide (G.graph.val.Adj u v)=decide (H.graph.val.Adj u v) at hb
    by_cases h₁ : G.graph.val.Adj u v <;>
      by_cases h₂ : H.graph.val.Adj u v <;> simp_all
  cases G
  cases H
  cases hg
  cases hr
  rfl

/-- The assertion of Proposition 2.2 for the actual stationary word
probabilities, with the good-colouring conditions from Lemma 2.1. -/
def ShortWordDataDeterminesGraph (n : ℕ) [Nontrivial (Fin n)] (m : ℕ+) : Prop :=
  ∀ (G H : RootedGraph n) (ξ η : VertexColouring n m),
    ¬ badReconstructionColouring G.graph.val ξ →
    ¬ badReconstructionColouring H.graph.val η →
    (∀ (k : Fin 4) (a : InitialPath (Fin (m:ℕ)) k.val),
      stationaryColourWordMass G ξ a = stationaryColourWordMass H η a) →
    G.graph.isoClass = H.graph.isoClass

/-- The observed frequencies of every word of length at most four
converge to those of the given fixed-coloured graph. -/
def matchesShortWords (G : RootedGraph n) (ξ : VertexColouring n m)
    (y : ColourRecord m) : Prop :=
  ∀ (k : Fin 4) (a : InitialPath (Fin (m:ℕ)) k.val),
    Tendsto (fun N => empiricalWordFrequency y N a)
      atTop (𝓝 (stationaryColourWordMass G ξ a))

theorem measurableSet_matchesShortWords (G : RootedGraph n) (ξ : VertexColouring n m) :
    MeasurableSet {y : ColourRecord m | matchesShortWords G ξ y} := by
  have he : {y : ColourRecord m | matchesShortWords G ξ y} =
      ⋂ k : Fin 4, ⋂ a : InitialPath (Fin (m:ℕ)) k.val,
        {y : ColourRecord m | Tendsto (fun N => empiricalWordFrequency y N a)
          atTop (𝓝 (stationaryColourWordMass G ξ a))} := by
    ext y
    simp [matchesShortWords]
  rw [he]
  exact MeasurableSet.iInter (fun k => MeasurableSet.iInter (fun a =>
    measurableSet_wordFrequency_tendsto a _))

theorem matchesShortWords_ae (G : RootedGraph n) (ξ : VertexColouring n m) :
    ∀ᵐ y ∂fixedColourRecordLaw G ξ, matchesShortWords G ξ y := by
  exact ae_all_iff.mpr (fun k => empiricalColourWordFrequency_ae_record G ξ k.val)

def hasGoodMatch (y : ColourRecord m) : Prop :=
  ∃ (G : RootedGraph n) (ξ : VertexColouring n m),
    ¬ badReconstructionColouring G.graph.val ξ ∧ matchesShortWords G ξ y

/-- Select a graph class with the observed limiting frequencies among all
good-coloured graphs, and return a fixed class if no such graph exists. -/
noncomputable def shortWordDecoder (fallback : GraphClass n) (y : ColourRecord m) :
    GraphClass n := by
  classical
  exact if h : hasGoodMatch (n := n) y then (Classical.choose h).graph.isoClass else fallback

theorem shortWordDecoder_eq_of_match (hdet : ShortWordDataDeterminesGraph n m)
    (fallback : GraphClass n) (G : RootedGraph n) (ξ : VertexColouring n m)
    (y : ColourRecord m) (hgood : ¬ badReconstructionColouring G.graph.val ξ)
    (hm : matchesShortWords G ξ y) :
    shortWordDecoder fallback y=G.graph.isoClass := by
  classical
  have h : hasGoodMatch (n := n) y := ⟨G,ξ,hgood,hm⟩
  unfold shortWordDecoder
  rw [dif_pos h]
  obtain ⟨η,hgood',hm'⟩ := Classical.choose_spec h
  apply hdet (Classical.choose h) G η ξ hgood' hgood
  intro k a
  exact tendsto_nhds_unique (hm' k a) (hm k a)

private def matchSet (B : Set (GraphClass n)) : Set (ColourRecord m) :=
  {y | ∃ (G : RootedGraph n) (ξ : VertexColouring n m),
    ¬ badReconstructionColouring G.graph.val ξ ∧
      matchesShortWords G ξ y ∧ G.graph.isoClass ∈ B}

private theorem measurableSet_matchSet (B : Set (GraphClass n)) :
    MeasurableSet (matchSet (m := m) B) := by
  letI : Finite (RootedGraph n) := finite_rootedGraphs n
  have he : matchSet (m := m) B =
      ⋃ G : RootedGraph n, ⋃ ξ : VertexColouring n m,
        ⋃ (_ : ¬ badReconstructionColouring G.graph.val ξ ∧ G.graph.isoClass∈B),
          {y : ColourRecord m | matchesShortWords G ξ y} := by
    ext y
    simp only [matchSet,Set.mem_ofPred_eq,Set.mem_iUnion,exists_prop]
    constructor
    · rintro ⟨G,ξ,hgood,hm,hB⟩
      exact ⟨G,ξ,⟨hgood,hB⟩,hm⟩
    · rintro ⟨G,ξ,⟨hgood,hB⟩,hm⟩
      exact ⟨G,ξ,hgood,hm,hB⟩
  rw [he]
  exact MeasurableSet.iUnion (fun G => MeasurableSet.iUnion (fun ξ =>
    MeasurableSet.iUnion (fun _ => measurableSet_matchesShortWords G ξ)))

private theorem measurableSet_hasGoodMatch :
    MeasurableSet {y : ColourRecord m | hasGoodMatch (n := n) y} := by
  have he : {y : ColourRecord m | hasGoodMatch (n := n) y} =
      matchSet (m := m) (Set.univ : Set (GraphClass n)) := by
    ext y
    simp [hasGoodMatch,matchSet]
  rw [he]
  exact measurableSet_matchSet _

/-- Measurability of the decoder on the infinite colour record. -/
theorem measurable_shortWordDecoder (hdet : ShortWordDataDeterminesGraph n m)
    (fallback : GraphClass n) : Measurable (shortWordDecoder (m := m) fallback) := by
  classical
  intro B _
  let U : Set (ColourRecord m) := {y | hasGoodMatch (n := n) y}
  have he : shortWordDecoder (m := m) fallback ⁻¹' B =
      matchSet B ∪ (if fallback∈B then Uᶜ else ∅) := by
    ext y
    change shortWordDecoder fallback y∈B ↔ y∈matchSet B ∪ _
    by_cases h : hasGoodMatch (n := n) y
    · obtain ⟨η,hgood,hm⟩ := Classical.choose_spec h
      have hd := shortWordDecoder_eq_of_match hdet fallback
        (Classical.choose h) η y hgood hm
      constructor
      · intro hy
        rw [hd] at hy
        exact Or.inl ⟨Classical.choose h,η,hgood,hm,hy⟩
      · rintro (hy | hy)
        · obtain ⟨G,ξ,hgood',hm',hB⟩ := hy
          rw [shortWordDecoder_eq_of_match hdet fallback G ξ y hgood' hm']
          exact hB
        · by_cases hb : fallback∈B
          · exact ((by simpa [hb,U] using hy : ¬hasGoodMatch (n := n) y) h).elim
          · simp [hb] at hy
    · have hnone : y∉matchSet (m := m) B := by
        rintro ⟨G,ξ,hgood,hm,_⟩
        exact h ⟨G,ξ,hgood,hm⟩
      have hd : shortWordDecoder (m := m) fallback y=fallback := by
        simp [shortWordDecoder,h]
      by_cases hb : fallback∈B <;> simp [hd,hb,hnone,U,h]
  rw [he]
  apply (measurableSet_matchSet B).union
  split_ifs
  · exact measurableSet_hasGoodMatch.compl
  · exact MeasurableSet.empty

/-- For a good colouring, the conditional error of the deterministic
short-word decoder is zero under the actual record law. -/
theorem shortWordDecoder_conditional_error_zero
    (hdet : ShortWordDataDeterminesGraph n m) (fallback : GraphClass n)
    (G : RootedGraph n) (ξ : VertexColouring n m)
    (hgood : ¬ badReconstructionColouring G.graph.val ξ) :
    conditionalRecordEvent G
      (ReconstructionRule.deterministic (shortWordDecoder fallback)
        (measurable_shortWordDecoder hdet fallback)).noiseLaw
      {p | (ReconstructionRule.deterministic (shortWordDecoder fallback)
        (measurable_shortWordDecoder hdet fallback)).run p ≠ G.graph.isoClass} ξ = 0 := by
  let A : Set (ColourRecord m) :=
    {y | shortWordDecoder fallback y ≠ G.graph.isoClass}
  have hcorrect : ∀ᵐ y ∂fixedColourRecordLaw G ξ,
      shortWordDecoder fallback y = G.graph.isoClass :=
    (matchesShortWords_ae G ξ).mono (fun y hy =>
      shortWordDecoder_eq_of_match hdet fallback G ξ y hgood hy)
  have hnull : fixedColourRecordLaw G ξ A = 0 := by
    simpa only [A,ae_iff] using hcorrect
  change ((fixedColourRecordLaw G ξ).prod (Measure.dirac ())).real
    {p : ColourRecord m × Unit | shortWordDecoder fallback p.1 ≠ G.graph.isoClass} = 0
  have he : {p : ColourRecord m × Unit |
      shortWordDecoder fallback p.1 ≠ G.graph.isoClass} = A ×ˢ Set.univ := by
    ext p
    simp [A]
  rw [he,measureReal_def,Measure.prod_prod,hnull,zero_mul,ENNReal.toReal_zero]

/-- The actual minimax upper bound follows from Proposition 2.2, the
colouring estimate, and the ergodic theorem for the observed words. -/
theorem graphReconstructionRisk_le_of_shortWordData
    (hn : 3 ≤ n) (hdet : ShortWordDataDeterminesGraph n m) :
    graphReconstructionRisk n m ≤
      12*((n:ℝ)/(m:ℕ) + (n:ℝ)^2/((m:ℕ):ℝ)^(3/2:ℝ) +
        (n:ℝ)^4/((m:ℕ):ℝ)^3) := by
  letI : Nonempty (Fin (m:ℕ)) := ⟨⟨0,m.pos⟩⟩
  let G₀ : RootedGraph n := ⟨⟨⊤,SimpleGraph.connected_top⟩,⟨0,by omega⟩⟩
  letI : Nonempty (RootedGraph n) := ⟨G₀⟩
  let fallback := G₀.graph.isoClass
  let r : ReconstructionRule n m := ReconstructionRule.deterministic
    (shortWordDecoder fallback) (measurable_shortWordDecoder hdet fallback)
  have herr (G : RootedGraph n) :
      r.errorProbability (colourRecordLaw G m) G.graph.isoClass ≤
        12*((n:ℝ)/(m:ℕ)+(n:ℝ)^2/((m:ℕ):ℝ)^(3/2:ℝ)+(n:ℝ)^4/((m:ℕ):ℝ)^3) := by
    let E : Set (VertexColouring n m) := {ξ | badReconstructionColouring G.graph.val ξ}
    let A : Set (ColourRecord m × r.Noise) := {p | r.run p ≠ G.graph.isoClass}
    rw [errorProbability_eq_finiteMean]
    change finiteMean (conditionalRecordEvent G r.noiseLaw A) ≤ _
    calc
      _ ≤ finiteMean (finiteEventIndicator E) := by
        classical
        apply finiteMean_mono
        intro ξ
        by_cases h : badReconstructionColouring G.graph.val ξ
        · have hh : finiteEventIndicator E ξ = 1 := by simp [finiteEventIndicator,E,h]
          rw [hh]
          exact measureReal_le_one
        · have hh : finiteEventIndicator E ξ = 0 := by simp [finiteEventIndicator,E,h]
          rw [hh]
          exact le_of_eq (shortWordDecoder_conditional_error_zero hdet fallback G ξ h)
      _ = (colouringProbability E : ℝ) :=
        finiteMean_indicator_colouringProbability_of_decidable E


      _ ≤ _ := by
        simpa only [E,Fintype.card_fin] using
          (colouringProbability_badReconstructionColouring_le (C := Fin (m:ℕ))
            G.graph.val G.graph.property (by simpa using hn))
  unfold graphReconstructionRisk minimaxErrorFor
  have hbdd : BddBelow (Set.range (fun q : ReconstructionRule n m =>
      ⨆ G : RootedGraph n, q.errorProbability (colourRecordLaw G m) G.graph.isoClass)) := by
    refine ⟨0,?_⟩
    rintro a ⟨q,rfl⟩
    let f : RootedGraph n → ℝ := fun G =>
      q.errorProbability (colourRecordLaw G m) G.graph.isoClass
    have hbound : BddAbove (Set.range f) := ⟨1,fun _ ⟨G,hG⟩ =>
      hG ▸ (q.errorProbability_mem_Icc (colourRecordLaw G m) G.graph.isoClass).2⟩
    exact (q.errorProbability_mem_Icc (colourRecordLaw G₀ m) G₀.graph.isoClass).1.trans
      (le_ciSup hbound G₀)
  exact ciInf_le_of_le hbdd r (ciSup_le herr)

end GraphReconstruction
