module

public import GraphReconstruction.ErgodicWords
public import GraphReconstruction.ColouringConditions
public import GraphReconstruction.SmallClassRecovery
import Mathlib.Tactic

/-!
# Stationary probabilities of short words

We derive the identities used in Proposition 2.2 from the actual
stationary word masses in ErgodicWords. The expressions below are
scaled by the sum of the degrees, not by an independent parameter.
-/

@[expose] public section

open Finset
open scoped BigOperators Matrix

namespace GraphReconstruction

variable {n : ℕ} [Nontrivial (Fin n)]
variable {C : Type*} [Fintype C] [DecidableEq C]

def shortWordOne (a : C) : InitialPath C 0 := fun _ => a

def shortWordTwo (a b : C) : InitialPath C 1 :=
  initialAppend (shortWordOne a) b

def shortWordThree (a b c : C) : InitialPath C 2 :=
  initialAppend (shortWordTwo a b) c

def shortWordFour (a b c d : C) : InitialPath C 3 :=
  initialAppend (shortWordThree a b c) d

@[simp] theorem initialWordFirst_append {k : ℕ} (a : InitialPath C k) (b : C) :
    initialWordFirst (initialAppend a b) = initialWordFirst a := by
  simp [initialWordFirst,initialAppend]

@[simp] theorem initialWordTail_append {k : ℕ} (a : InitialPath C k) (b : C) :
    initialWordTail (k+1) (initialAppend a b) = initialWordTail k a ++ [b] := by
  rw [initialWordTail_succ,initialRestrict_append,initialLast_append]

/-- The stationary word mass written with a list of successive colours. -/
noncomputable def stationaryListWordMass (G : RootedGraph n) (ξ : Fin n → C)
    (a : C) (as : List C) : ℝ :=
  ∑ u : Fin n, stationaryVertexMass G u *
    colourWordProbability ξ (actualTransitionMatrix G) u a as

theorem stationaryColourWordMass_eq_list [MeasurableSpace C] [MeasurableSingletonClass C]
    (G : RootedGraph n) (ξ : Fin n → C) {k : ℕ} (a : InitialPath C k) :
    stationaryColourWordMass G ξ a =
      stationaryListWordMass G ξ (initialWordFirst a) (initialWordTail k a) := by
  rw [stationaryColourWordMass_eq_initial_mixture]
  unfold stationaryListWordMass
  apply Finset.sum_congr rfl
  intro u _
  rw [fixedColourRecordLaw_prefix_toReal_eq_matrix]
  rfl

theorem stationaryColourWordMass_one [MeasurableSpace C] [MeasurableSingletonClass C]
    (G : RootedGraph n) (ξ : Fin n → C) (a : C) :
    stationaryColourWordMass G ξ (shortWordOne a) = stationaryListWordMass G ξ a [] := by
  rw [stationaryColourWordMass_eq_list]
  simp [shortWordOne,initialWordFirst,initialWordTail]

theorem stationaryColourWordMass_two [MeasurableSpace C] [MeasurableSingletonClass C]
    (G : RootedGraph n) (ξ : Fin n → C) (a b : C) :
    stationaryColourWordMass G ξ (shortWordTwo a b) = stationaryListWordMass G ξ a [b] := by
  rw [stationaryColourWordMass_eq_list]
  simp [shortWordTwo,shortWordOne,initialWordFirst,initialWordTail,initialAppend]

theorem stationaryColourWordMass_three [MeasurableSpace C] [MeasurableSingletonClass C]
    (G : RootedGraph n) (ξ : Fin n → C) (a b c : C) :
    stationaryColourWordMass G ξ (shortWordThree a b c) = stationaryListWordMass G ξ a [b,c] := by
  rw [stationaryColourWordMass_eq_list]
  simp [shortWordThree,shortWordTwo,shortWordOne,initialWordFirst,initialWordTail,initialAppend]

theorem stationaryColourWordMass_four [MeasurableSpace C] [MeasurableSingletonClass C]
    (G : RootedGraph n) (ξ : Fin n → C) (a b c d : C) :
    stationaryColourWordMass G ξ (shortWordFour a b c d) = stationaryListWordMass G ξ a [b,c,d] := by
  rw [stationaryColourWordMass_eq_list]
  simp [shortWordFour,shortWordThree,shortWordTwo,shortWordOne,initialWordFirst,initialWordTail,initialAppend]

/-- The number of neighbours of vertex u of the prescribed colour. -/
noncomputable def neighbourColourCount (G : RootedGraph n) (ξ : Fin n → C)
    (u : Fin n) (a : C) : ℕ :=
  (neighboursIn G.graph.val (colourClass ξ a) u).card

theorem neighbourColourCount_eq_sum (G : RootedGraph n) (ξ : Fin n → C)
    (u : Fin n) (a : C) :
    (neighbourColourCount G ξ u a : ℝ) =
      ∑ v : Fin n, if ξ v = a then walkEdgeIndicator G u v else 0 := by
  classical
  unfold neighbourColourCount
  have he : neighboursIn G.graph.val (colourClass ξ a) u =
      Finset.univ.filter (fun v => ξ v=a ∧ G.graph.val.Adj u v) := by
    ext v
    simp
  rw [he]
  have hs : (∑ v : Fin n, if ξ v = a ∧ G.graph.val.Adj u v then (1:ℝ) else 0) =
      ((Finset.univ.filter (fun v => ξ v=a ∧ G.graph.val.Adj u v)).card:ℝ) := by
    rw [← Finset.sum_filter]
    simp
  rw [← hs]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hc : ξ v=a <;> by_cases hv : G.graph.val.Adj u v <;>
    simp [hc,hv,walkEdgeIndicator]

theorem neighbourColourCount_sum (G : RootedGraph n) (ξ : Fin n → C)
    (u : Fin n) :
    ∑ a : C, neighbourColourCount G ξ u a = (walkNeighbours G u).card := by
  classical
  have h : (∑ a : C, (neighbourColourCount G ξ u a : ℝ)) = walkDegree G u := by
    simp_rw [neighbourColourCount_eq_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ v : Fin n, walkEdgeIndicator G u v := by
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.sum_eq_single (ξ v)]
        · simp
        · intro a _ ha
          simp [Ne.symm ha]
        · simp
      _ = _ := walkEdgeIndicator_sum G u
  rw [← Nat.cast_sum,walkDegree] at h
  exact_mod_cast h

theorem neighbourColourCount_exists_one (G : RootedGraph n) (ξ : Fin n → C)
    (u : Fin n) (h : hasUniqueColourIn (neighboursIn G.graph.val Finset.univ u) ξ) :
    ∃ a, neighbourColourCount G ξ u a = 1 := by
  classical
  obtain ⟨v,hv,hunique⟩ := h
  refine ⟨ξ v,?_⟩
  have he : neighboursIn G.graph.val (colourClass ξ (ξ v)) u = {v} := by
    ext w
    simp only [mem_neighboursIn,mem_colourClass,Finset.mem_singleton]
    constructor
    · rintro ⟨hw,ha⟩
      exact hunique w ((mem_neighboursIn _ _ _ _).mpr ⟨Finset.mem_univ _,ha⟩) hw
    · rintro rfl
      exact ⟨rfl,(mem_neighboursIn _ _ _ _).mp hv |>.2⟩
  simp [neighbourColourCount,he]

/-- The conditional probability of the colour of the next vertex. -/
noncomputable def neighbourColourProportion (G : RootedGraph n) (ξ : Fin n → C)
    (u : Fin n) (a : C) : ℝ :=
  (neighbourColourCount G ξ u a : ℝ) / walkDegree G u

theorem neighbourColourProportion_eq_sum (G : RootedGraph n) (ξ : Fin n → C)
    (u : Fin n) (a : C) :
    neighbourColourProportion G ξ u a =
      ∑ v : Fin n, if ξ v=a then actualTransitionMatrix G u v else 0 := by
  unfold neighbourColourProportion
  rw [neighbourColourCount_eq_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro v _
  rw [actualTransitionMatrix_eq_edge_div_degree]
  split_ifs <;> simp

theorem neighbourColourProportion_sum (G : RootedGraph n) (ξ : Fin n → C)
    (u : Fin n) : ∑ a : C, neighbourColourProportion G ξ u a = 1 := by
  unfold neighbourColourProportion
  rw [← Finset.sum_div,← Nat.cast_sum,neighbourColourCount_sum]
  exact div_self (ne_of_gt (walkDegree_pos G u))

/-- The ordered adjacent-pair count for two colours, also when they agree. -/
noncomputable def orderedColourEdges (G : RootedGraph n) (ξ : Fin n → C) (a b : C) : ℕ :=
  ∑ u ∈ colourClass ξ a, neighbourColourCount G ξ u b

theorem orderedColourEdges_sum (G : RootedGraph n) (ξ : Fin n → C) (a : C) :
    ∑ b : C, orderedColourEdges G ξ a b =
      ∑ u ∈ colourClass ξ a, (walkNeighbours G u).card := by
  unfold orderedColourEdges
  rw [Finset.sum_comm]
  simp_rw [neighbourColourCount_sum]

noncomputable def totalDegree (G : RootedGraph n) : ℝ :=
  ∑ u : Fin n, walkDegree G u

theorem totalDegree_pos (G : RootedGraph n) : 0 < totalDegree G :=
  totalWalkDegree_pos G

theorem totalDegree_mul_stationary (G : RootedGraph n) (u : Fin n) :
    totalDegree G * stationaryVertexMass G u = walkDegree G u := by
  unfold stationaryVertexMass
  change totalDegree G * (walkDegree G u / totalDegree G) = _
  field_simp [ne_of_gt (totalDegree_pos G)]

theorem degree_mul_transition (G : RootedGraph n) (u v : Fin n) :
    walkDegree G u * actualTransitionMatrix G u v = walkEdgeIndicator G u v := by
  rw [actualTransitionMatrix_eq_edge_div_degree]
  field_simp [ne_of_gt (walkDegree_pos G u)]

theorem colourWordProbability_one_step (G : RootedGraph n) (ξ : Fin n → C)
    (u : Fin n) (a b : C) :
    colourWordProbability ξ (actualTransitionMatrix G) u a [b] =
      if ξ u=a then neighbourColourProportion G ξ u b else 0 := by
  rw [colourWordProbability_cons]
  simp only [colourWordProbability_nil]
  rw [neighbourColourProportion_eq_sum]
  have he : (∑ v : Fin n, actualTransitionMatrix G u v *
      (if ξ v=b then (1:ℝ) else 0)) =
      ∑ v : Fin n, if ξ v=b then actualTransitionMatrix G u v else 0 := by
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> simp
  rw [he]
  split_ifs <;> simp

theorem scaledStationaryListWordMass_one (G : RootedGraph n) (ξ : Fin n → C) (a : C) :
    totalDegree G * stationaryListWordMass G ξ a [] =
      ∑ u ∈ colourClass ξ a, walkDegree G u := by
  unfold stationaryListWordMass colourClass
  rw [Finset.mul_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  rw [← mul_assoc,totalDegree_mul_stationary,colourWordProbability_nil]
  by_cases h : ξ u=a <;> simp [h]

theorem scaledStationaryListWordMass_two (G : RootedGraph n) (ξ : Fin n → C) (a b : C) :
    totalDegree G * stationaryListWordMass G ξ a [b] =
      (orderedColourEdges G ξ a b : ℝ) := by
  unfold stationaryListWordMass orderedColourEdges colourClass
  rw [Finset.mul_sum,Nat.cast_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  rw [← mul_assoc,totalDegree_mul_stationary,colourWordProbability_one_step]
  by_cases h : ξ u=a
  · simp only [h,if_true,neighbourColourProportion]
    field_simp [ne_of_gt (walkDegree_pos G u)]
  · simp [h]

/-- Conditioning on the first step, using reversibility, moves the first
colour to a neighbour count of the next vertex. -/
theorem scaledStationaryListWordMass_cons (G : RootedGraph n) (ξ : Fin n → C)
    (a b : C) (as : List C) :
    totalDegree G * stationaryListWordMass G ξ a (b::as) =
      ∑ v : Fin n, (neighbourColourCount G ξ v a : ℝ) *
        colourWordProbability ξ (actualTransitionMatrix G) v b as := by
  classical
  let f := fun v => colourWordProbability ξ (actualTransitionMatrix G) v b as
  unfold stationaryListWordMass
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc,totalDegree_mul_stationary,colourWordProbability_cons]
  have h : (∑ u : Fin n, walkDegree G u *
      ((if ξ u=a then (1:ℝ) else 0) *
        ∑ v : Fin n, actualTransitionMatrix G u v * f v)) =
      ∑ u : Fin n, ∑ v : Fin n, (if ξ u=a then walkEdgeIndicator G u v else 0)*f v := by
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hu : ξ u=a
    · simp only [hu,if_true,one_mul,← mul_assoc,degree_mul_transition]
    · simp [hu]
  change (∑ u : Fin n, walkDegree G u *
      ((if ξ u=a then (1:ℝ) else 0) *
        ∑ v : Fin n, actualTransitionMatrix G u v * f v)) = _
  rw [h,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_mul,neighbourColourCount_eq_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [walkEdgeIndicator_symm G u v]

/-- The Gram matrix formula of Step 1, using all middle vertices of colour b. -/
theorem scaledStationaryListWordMass_three (G : RootedGraph n) (ξ : Fin n → C)
    (a b c : C) :
    totalDegree G * stationaryListWordMass G ξ a [b,c] =
      ∑ v ∈ colourClass ξ b, walkDegree G v *
        neighbourColourProportion G ξ v a * neighbourColourProportion G ξ v c := by
  rw [scaledStationaryListWordMass_cons]
  unfold colourClass
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  rw [colourWordProbability_one_step]
  by_cases h : ξ v=b
  · simp only [h,if_true,neighbourColourProportion]
    field_simp [ne_of_gt (walkDegree_pos G v)] <;> ring
  · simp [h]

/-- The four-colour formula, expressed by the two middle vertices and the
proportions of their neighbours of the first and last colours. -/
theorem scaledStationaryListWordMass_four (G : RootedGraph n) (ξ : Fin n → C)
    (a b c d : C) :
    totalDegree G * stationaryListWordMass G ξ a [b,c,d] =
      ∑ u ∈ colourClass ξ b, ∑ v ∈ colourClass ξ c,
        neighbourColourProportion G ξ u a * walkEdgeIndicator G u v *
          neighbourColourProportion G ξ v d := by
  classical
  rw [scaledStationaryListWordMass_cons]
  unfold colourClass
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  rw [colourWordProbability_cons]
  by_cases hu : ξ u=b
  · simp only [hu,if_true,one_mul,Finset.mul_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    rw [colourWordProbability_one_step,actualTransitionMatrix_eq_edge_div_degree]
    by_cases hv : ξ v=c
    · simp only [hv,if_true,neighbourColourProportion]
      ring
    · simp [hv]
  · simp [hu]

end GraphReconstruction
