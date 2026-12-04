module

public import GraphReconstruction.ErgodicOccupation
import Mathlib.Tactic

/-!
# The ergodic theorem for finite words

We extend the almost-sure convergence of the occupation frequencies
to finite vertex words, using the centered next-step residual for
the indicator of the preceding word. Summation over the vertex words
with the prescribed colours proves the word-frequency formula for the
actual observation law. The initial vertex is arbitrary and there is
no aperiodicity assumption.
-/

@[expose] public section

open Finset Function Filter Topology MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators Matrix ENNReal

namespace GraphReconstruction

section Words

variable {V : Type*}

/-- A word with times 0,...,k occurs at time j in the sequence x. -/
def wordOccurs {k : ℕ} (x : ℕ → V) (j : ℕ) (w : InitialPath V k) : Prop :=
  ∀ i : Finset.Iic k, x (j+i.val) = w i

noncomputable def wordOccurrence {k : ℕ} (x : ℕ → V) (j : ℕ)
    (w : InitialPath V k) : ℝ :=
  @ite ℝ (wordOccurs x j w) (Classical.propDecidable _) 1 0

/-- The empirical frequency of the word w in the first N starting positions. -/
noncomputable def empiricalWordFrequency {k : ℕ} (x : ℕ → V) (N : ℕ)
    (w : InitialPath V k) : ℝ :=
  (∑ j ∈ Finset.range N, wordOccurrence x j w)/(N:ℝ)

theorem wordOccurs_append_iff {k : ℕ} (x : ℕ → V) (j : ℕ)
    (w : InitialPath V k) (v : V) :
    wordOccurs x j (initialAppend w v) ↔
      wordOccurs x j w ∧ x (j+k+1) = v := by
  constructor
  · intro h
    constructor
    · intro i
      have hi := Finset.mem_Iic.mp i.property
      have hh := h ⟨i.val,Finset.mem_Iic.mpr (by omega)⟩
      simpa [initialAppend,hi] using hh
    · have hh := h ⟨k+1,by simp⟩
      simpa [initialAppend,Nat.add_assoc] using hh
  · rintro ⟨h,hv⟩ i
    by_cases hi : i.val ≤ k
    · have hh := h ⟨i.val,Finset.mem_Iic.mpr hi⟩
      simpa [initialAppend,hi] using hh
    · have he : i.val = k+1 := by
        have h' := Finset.mem_Iic.mp i.property
        omega
      simpa [initialAppend,hi,he,Nat.add_assoc] using hv

theorem wordOccurrence_append {k : ℕ} (x : ℕ → V) (j : ℕ)
    (w : InitialPath V k) (v : V) :
    wordOccurrence x j (initialAppend w v) =
      wordOccurrence x j w *
        @ite ℝ (x (j+k+1)=v) (Classical.propDecidable _) 1 0 := by
  classical
  unfold wordOccurrence
  rw [wordOccurs_append_iff]
  by_cases h : wordOccurs x j w <;> by_cases hv : x (j+k+1)=v <;> simp [h,hv]

theorem wordOccurs_zero_iff (x : ℕ → V) (j : ℕ) (w : InitialPath V 0) :
    wordOccurs x j w ↔ x j = initialLast w := by
  constructor
  · intro h
    simpa [initialLast] using h ⟨0,by simp⟩
  · intro h i
    have hival : i.val = 0 := by
      have h' := Finset.mem_Iic.mp i.property
      omega
    have he : i = (⟨0, by simp⟩ : Finset.Iic 0) := Subtype.ext hival
    subst i
    simpa [initialLast] using h

end Words

section ActualWalk

variable {n : ℕ} [Nontrivial (Fin n)]

private noncomputable def wordHistoryMultiplier {k : ℕ} (w : InitialPath (Fin n) k)
    (t : ℕ) (y : InitialPath (Fin n) t) : ℝ :=
  if h : k ≤ t then
    @ite ℝ (∀ i : Finset.Iic k,
      y ⟨t-k+i.val,Finset.mem_Iic.mpr (by
        have hi := Finset.mem_Iic.mp i.property
        omega)⟩ = w i) (Classical.propDecidable _) 1 0
  else 0

private theorem wordHistoryMultiplier_abs_le {k : ℕ} (w : InitialPath (Fin n) k)
    (t : ℕ) (y : InitialPath (Fin n) t) :
    |wordHistoryMultiplier w t y| ≤ 1 := by
  classical
  unfold wordHistoryMultiplier
  split_ifs <;> norm_num

private theorem wordHistoryMultiplier_before {k : ℕ} (w : InitialPath (Fin n) k)
    (t : ℕ) (ht : t < k) (y : InitialPath (Fin n) t) :
    wordHistoryMultiplier w t y = 0 := by
  simp [wordHistoryMultiplier,not_le.mpr ht]

private theorem wordHistoryMultiplier_at {k : ℕ} (w : InitialPath (Fin n) k)
    (x : ℕ → Fin n) (j : ℕ) :
    wordHistoryMultiplier w (j+k) (frestrictLe (j+k) x) =
      wordOccurrence x j w := by
  classical
  unfold wordHistoryMultiplier wordOccurrence wordOccurs
  rw [dif_pos (show k ≤ j+k by omega)]
  simp only [Nat.add_sub_cancel,frestrictLe,Finset.restrict]
  by_cases h : ∀ i : Finset.Iic k, x (j+i.val) = w i <;> simp [h]

/-- Each extension of a word is its conditional transition probability
times the preceding word indicator, plus a centered history residual. -/
private theorem wordExtension_residual (G : RootedGraph n) {k : ℕ}
    (w : InitialPath (Fin n) k) (v : Fin n) (x : ℕ → Fin n) (j : ℕ) :
    historyResidual G (wordHistoryMultiplier w) (fun _ => v) (j+k) x =
      wordOccurrence x j (initialAppend w v) -
        wordOccurrence x j w * actualTransitionMatrix G (initialLast w) v := by
  classical
  rw [historyResidual,wordHistoryMultiplier_at,wordOccurrence_append,nextResidual]
  by_cases h : wordOccurs x j w
  · have hx : x (j+k)=initialLast w := h ⟨k,by simp⟩
    simp [wordOccurrence,h,hx]
  · simp [wordOccurrence,h]

private theorem wordExtension_residual_sum (G : RootedGraph n) {k : ℕ}
    (w : InitialPath (Fin n) k) (v : Fin n) (x : ℕ → Fin n) (N : ℕ) :
    (∑ t ∈ Finset.range (N+k),
      historyResidual G (wordHistoryMultiplier w) (fun _ => v) t x)/(N:ℝ) =
      empiricalWordFrequency x N (initialAppend w v) -
        empiricalWordFrequency x N w * actualTransitionMatrix G (initialLast w) v := by
  have hzero : (∑ t ∈ Finset.range k,
      historyResidual G (wordHistoryMultiplier w) (fun _ => v) t x) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    simp [historyResidual,wordHistoryMultiplier_before w t (Finset.mem_range.mp ht)]
  have hsum : (∑ t ∈ Finset.range (N+k),
      historyResidual G (wordHistoryMultiplier w) (fun _ => v) t x) =
      ∑ j ∈ Finset.range N, (wordOccurrence x j (initialAppend w v) -
        wordOccurrence x j w * actualTransitionMatrix G (initialLast w) v) := by
    rw [Nat.add_comm N k, Finset.sum_range_add,hzero,zero_add]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.add_comm k j,wordExtension_residual]
  rw [hsum,Finset.sum_sub_distrib,← Finset.sum_mul,sub_div]
  unfold empiricalWordFrequency
  ring

/-- The empirical frequencies of an extended word and its prefix have the
same one-step relation in the limit as their stationary probabilities. -/
theorem empiricalWordFrequency_extension_ae (G : RootedGraph n) {k : ℕ}
    (w : InitialPath (Fin n) k) (v : Fin n) :
    ∀ᵐ x ∂walkTrajectory G,
      Tendsto (fun N => empiricalWordFrequency x N (initialAppend w v) -
        empiricalWordFrequency x N w * actualTransitionMatrix G (initialLast w) v)
        atTop (𝓝 0) := by
  filter_upwards [historyResidual_ae_tendsto_zero G (wordHistoryMultiplier w)
    (fun _ => v) (wordHistoryMultiplier_abs_le w)] with x hx
  have hshift : Tendsto (fun N : ℕ => N+k) atTop atTop :=
    tendsto_atTop.mpr (fun B =>
      (eventually_ge_atTop B).mono (fun N hN => by omega))
  have hres := hx.comp hshift
  have hinv : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hfac : Tendsto (fun N : ℕ => ((N+k:ℕ):ℝ)/(N:ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).add (hinv.const_mul (k:ℝ))
    simp only [mul_zero,add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    push_cast
    field_simp [show (N:ℝ) ≠ 0 by positivity] <;> ring
  have hh := hres.mul hfac
  simp only [zero_mul] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  change ((∑ i ∈ Finset.range (N+k),
    historyResidual G (wordHistoryMultiplier w) (fun _ => v) i x)/((N+k:ℕ):ℝ)) *
      (((N+k:ℕ):ℝ)/(N:ℝ)) = _
  have he : ((N+k:ℕ):ℝ) ≠ 0 := by positivity
  calc
    _ = (∑ i ∈ Finset.range (N+k),
        historyResidual G (wordHistoryMultiplier w) (fun _ => v) i x)/(N:ℝ) := by
      field_simp [he,show (N:ℝ) ≠ 0 by positivity] <;> ring
    _ = _ := wordExtension_residual_sum G w v x N

/-- Stationary probability of a particular finite vertex path. -/
noncomputable def stationaryPathMass (G : RootedGraph n) :
    (k : ℕ) → InitialPath (Fin n) k → ℝ
  | 0,w => stationaryVertexMass G (initialLast w)
  | k+1,w => stationaryPathMass G k (initialRestrict w) *
      actualTransitionMatrix G (initialLast (initialRestrict w)) (initialLast w)

theorem stationaryPathMass_append (G : RootedGraph n) {k : ℕ}
    (w : InitialPath (Fin n) k) (v : Fin n) :
    stationaryPathMass G (k+1) (initialAppend w v) =
      stationaryPathMass G k w * actualTransitionMatrix G (initialLast w) v := by
  simp only [stationaryPathMass,initialRestrict_append,initialLast_append]

/-- The finite-word ergodic theorem for the actual vertex trajectory,
from every starting vertex on every finite connected graph. -/
theorem empiricalVertexWordFrequency_ae (G : RootedGraph n) (k : ℕ) :
    ∀ᵐ x ∂walkTrajectory G, ∀ w : InitialPath (Fin n) k,
      Tendsto (fun N => empiricalWordFrequency x N w) atTop (𝓝 (stationaryPathMass G k w)) := by
  induction k with
  | zero =>
    filter_upwards [empiricalVertexMass_ae_tendsto G] with x hx
    intro w
    have he (N : ℕ) : empiricalWordFrequency x N w =
        empiricalVertexMass x N (initialLast w) := by
      classical
      simp [empiricalWordFrequency,empiricalVertexMass,wordOccurrence,wordOccurs_zero_iff]
    simpa only [he,stationaryPathMass] using (hx (initialLast w))
  | succ k ih =>
    have he : ∀ᵐ x ∂walkTrajectory G, ∀ w : InitialPath (Fin n) (k+1),
        Tendsto (fun N => empiricalWordFrequency x N w -
          empiricalWordFrequency x N (initialRestrict w) *
            actualTransitionMatrix G (initialLast (initialRestrict w)) (initialLast w))
          atTop (𝓝 0) := by
      apply ae_all_iff.mpr
      intro w
      simpa only [initialAppend_restrict_last] using
        empiricalWordFrequency_extension_ae G (initialRestrict w) (initialLast w)
    filter_upwards [ih,he] with x hx hy
    intro w
    have hh := ((hx (initialRestrict w)).mul_const
      (actualTransitionMatrix G (initialLast (initialRestrict w)) (initialLast w))).add (hy w)
    simp only [add_zero] at hh
    refine hh.congr (fun N => ?_)
    ring

/-- The stationary path probability is exactly the mixture of the finite
initial-path probabilities for the walk with the stationary initial law. -/
theorem stationaryPathMass_eq_initial_mixture (G : RootedGraph n) (k : ℕ)
    (w : InitialPath (Fin n) k) :
    stationaryPathMass G k w =
      ∑ v : Fin n, stationaryVertexMass G v *
        initialPathMass (⟨G.graph,v⟩ : RootedGraph n) k w := by
  classical
  induction k with
  | zero =>
    have hmass (v : Fin n) :
        initialPathMass (⟨G.graph,v⟩ : RootedGraph n) 0 w =
          if v=initialLast w then 1 else 0 := by
      unfold initialPathMass
      rw [walkTrajectory_prefix_zero]
      have he : w=(fun _ => v) ↔ v=initialLast w := by
        constructor
        · intro h
          exact (congrFun h ⟨0,by simp⟩).symm
        · intro h
          funext i
          have hival : i.val = 0 := by
            have h' := Finset.mem_Iic.mp i.property
            omega
          have hi : i = (⟨0, by simp⟩ : Finset.Iic 0) := Subtype.ext hival
          subst i
          exact h.symm
      simp only [he]
      split_ifs <;> simp
    simp_rw [hmass]
    rw [Finset.sum_eq_single (initialLast w)]
    · simp [stationaryPathMass]
    · intro v _ hv
      simp [hv]
    · simp
  | succ k ih =>
    let w₀ := initialRestrict w
    let u := initialLast w
    have he : initialAppend w₀ u = w := initialAppend_restrict_last w
    rw [← he,stationaryPathMass_append,ih]
    simp_rw [initialPathMass_append]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    have hP : actualTransitionMatrix (⟨G.graph,v⟩ : RootedGraph n) =
        actualTransitionMatrix G := rfl
    rw [hP]
    ring

end ActualWalk

section ColourWords

variable {n : ℕ} [Nontrivial (Fin n)]
variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The stationary probability of the given colour word, obtained by summing
the stationary vertex path probabilities over compatible paths. -/
noncomputable def stationaryColourWordMass (G : RootedGraph n) (ξ : Fin n → C)
    {k : ℕ} (a : InitialPath C k) : ℝ :=
  ∑ w : InitialPath (Fin n) k,
    if colourPrefixMap ξ k w = a then stationaryPathMass G k w else 0

private theorem wordOccurrence_colour_sum (ξ : Fin n → C) (x : ℕ → Fin n)
    {k : ℕ} (a : InitialPath C k) (j : ℕ) :
    wordOccurrence (fixedColourMap ξ x) j a =
      ∑ w : InitialPath (Fin n) k,
        if colourPrefixMap ξ k w = a then wordOccurrence x j w else 0 := by
  classical
  let w₀ : InitialPath (Fin n) k := fun i => x (j+i.val)
  have hocc (w : InitialPath (Fin n) k) : wordOccurs x j w ↔ w₀=w := by
    unfold wordOccurs
    exact ⟨fun h => funext h,fun h i => congrFun h i⟩
  have hc : wordOccurs (fixedColourMap ξ x) j a ↔ colourPrefixMap ξ k w₀=a := by
    unfold wordOccurs fixedColourMap colourPrefixMap
    exact funext_iff.symm
  rw [Finset.sum_eq_single w₀]
  · simp [wordOccurrence,hocc,hc]
  · intro w _ hw
    simp [wordOccurrence,hocc,Ne.symm hw]
  · simp

theorem empiricalColourWordFrequency_sum (ξ : Fin n → C) (x : ℕ → Fin n)
    {k : ℕ} (a : InitialPath C k) (N : ℕ) :
    empiricalWordFrequency (fixedColourMap ξ x) N a =
      ∑ w : InitialPath (Fin n) k,
        if colourPrefixMap ξ k w = a then empiricalWordFrequency x N w else 0 := by
  classical
  unfold empiricalWordFrequency
  simp_rw [wordOccurrence_colour_sum ξ x a]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : colourPrefixMap ξ k w=a <;> simp [h]

/-- Almost-sure convergence of colour-word frequencies on the actual
vertex trajectory, for every fixed colouring and every word length. -/
theorem empiricalColourWordFrequency_ae_walk (G : RootedGraph n) (ξ : Fin n → C)
    (k : ℕ) :
    ∀ᵐ x ∂walkTrajectory G, ∀ a : InitialPath C k,
      Tendsto (fun N => empiricalWordFrequency (fixedColourMap ξ x) N a)
        atTop (𝓝 (stationaryColourWordMass G ξ a)) := by
  filter_upwards [empiricalVertexWordFrequency_ae G k] with x hx
  intro a
  have h := tendsto_finsetSum (Finset.univ : Finset (InitialPath (Fin n) k))
    (fun w _ => show Tendsto
      (fun N => if colourPrefixMap ξ k w=a then empiricalWordFrequency x N w else 0)
      atTop (𝓝 (if colourPrefixMap ξ k w=a then stationaryPathMass G k w else 0)) from by
        split_ifs with hw
        · exact hx w
        · exact tendsto_const_nhds)
  simpa only [stationaryColourWordMass,empiricalColourWordFrequency_sum] using h

variable [MeasurableSpace C] [MeasurableSingletonClass C]

theorem measurable_wordOccurrence {k : ℕ} (a : InitialPath C k) (j : ℕ) :
    Measurable (fun x : ℕ → C => wordOccurrence x j a) := by
  let f : InitialPath C k → ℝ := fun w =>
    @ite ℝ (w=a) (Classical.propDecidable _) 1 0
  have hm : Measurable (fun x : ℕ → C => fun i : Finset.Iic k => x (j+i.val)) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply (j+i.val))
  have he : (fun x : ℕ → C => wordOccurrence x j a) =
      fun x => f (fun i => x (j+i.val)) := by
    funext x
    unfold wordOccurrence wordOccurs f
    rw [← funext_iff]
  rw [he]
  exact (measurable_of_countable f).comp hm

theorem measurable_empiricalWordFrequency {k : ℕ} (a : InitialPath C k) (N : ℕ) :
    Measurable (fun x : ℕ → C => empiricalWordFrequency x N a) := by
  unfold empiricalWordFrequency
  have h := Finset.measurable_sum (Finset.range N) (fun j _ => measurable_wordOccurrence a j)
  exact h.div_const _

/-- The event that the empirical frequency of a word tends to a specified
number is measurable in the infinite record. -/
theorem measurableSet_wordFrequency_tendsto {k : ℕ} (a : InitialPath C k) (p : ℝ) :
    MeasurableSet {x : ℕ → C |
      Tendsto (fun N => empiricalWordFrequency x N a) atTop (𝓝 p)} := by
  let E : ℕ → ℕ → Set (ℕ → C) := fun r N =>
    {x | |empiricalWordFrequency x N a-p| < 1/((r:ℝ)+1)}
  have hE (r N : ℕ) : MeasurableSet (E r N) := by
    exact measurableSet_lt (by
      simpa [Real.norm_eq_abs] using
        ((measurable_empiricalWordFrequency a N).sub measurable_const).norm) measurable_const
  have he : {x : ℕ → C | Tendsto (fun N => empiricalWordFrequency x N a) atTop (𝓝 p)} =
      ⋂ r : ℕ, ⋃ K : ℕ, ⋂ N : ℕ, ⋂ (_ : K ≤ N), E r N := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_iInter,Set.mem_iUnion]
    constructor
    · intro h r
      obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp h _ (show 0 < 1/((r:ℝ)+1) by positivity)
      exact ⟨K,fun N hN => by simpa [E,Real.dist_eq] using hK N hN⟩
    · intro h
      apply Metric.tendsto_atTop.mpr
      intro ε hε
      obtain ⟨r,hr⟩ := exists_nat_gt (1/ε)
      have hsmall : 1/((r:ℝ)+1) < ε := by
        have hh := (div_lt_iff₀ hε).mp hr
        apply (div_lt_iff₀ (show 0 < (r:ℝ)+1 by positivity)).mpr
        linarith only [hh,hε]
      obtain ⟨K,hK⟩ := h r
      refine ⟨K,fun N hN => ?_⟩
      have hh : |empiricalWordFrequency x N a-p| < 1/((r:ℝ)+1) := hK N hN
      simpa [Real.dist_eq] using hh.trans hsmall
  rw [he]
  exact MeasurableSet.iInter (fun r => MeasurableSet.iUnion (fun K =>
    MeasurableSet.iInter (fun N => MeasurableSet.iInter (fun _ => hE r N))))

/-- The ergodic theorem needed for the upper bound of Theorem 1.1:
the almost-sure limit of each observed word frequency is its stationary
probability, under the actual infinite conditional colour-record law. -/
theorem empiricalColourWordFrequency_ae_record (G : RootedGraph n)
    (ξ : Fin n → C) (k : ℕ) :
    ∀ᵐ y ∂fixedColourRecordLaw G ξ, ∀ a : InitialPath C k,
      Tendsto (fun N => empiricalWordFrequency y N a)
        atTop (𝓝 (stationaryColourWordMass G ξ a)) := by
  apply ae_all_iff.mpr
  intro a
  unfold fixedColourRecordLaw
  rw [ae_map_iff (measurable_fixedColourMap ξ).aemeasurable
    (measurableSet_wordFrequency_tendsto a _)]
  exact (empiricalColourWordFrequency_ae_walk G ξ k).mono (fun _ hx => hx a)

/-- The stationary colour-word mass agrees with the actual finite-word
probabilities for the walk whose starting vertex has the stationary law. -/
theorem stationaryColourWordMass_eq_initial_mixture (G : RootedGraph n)
    (ξ : Fin n → C) {k : ℕ} (a : InitialPath C k) :
    stationaryColourWordMass G ξ a =
      ∑ v : Fin n, stationaryVertexMass G v *
        (((fixedColourRecordLaw (⟨G.graph,v⟩ : RootedGraph n) ξ).map
          (frestrictLe k)) {a}).toReal := by
  classical
  unfold stationaryColourWordMass
  simp_rw [stationaryPathMass_eq_initial_mixture, fixedColourRecordLaw_prefix_sum]
  have hsum (v : Fin n) :
      (∑ w : InitialPath (Fin n) k, if colourPrefixMap ξ k w=a then
        ((walkTrajectory (⟨G.graph,v⟩ : RootedGraph n)).map (frestrictLe k) {w}) else 0).toReal =
      ∑ w : InitialPath (Fin n) k, if colourPrefixMap ξ k w=a then
        initialPathMass (⟨G.graph,v⟩ : RootedGraph n) k w else 0 := by
    rw [ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro w _
      split_ifs <;> simp [initialPathMass]
    · intro w _
      split_ifs
      · exact measure_ne_top _ _
      · simp
  simp_rw [hsum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : colourPrefixMap ξ k w=a <;> simp [h]

end ColourWords

end GraphReconstruction
