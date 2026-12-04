module

public import GraphReconstruction.StationaryShortWords
public import GraphReconstruction.ReconstructionTypes
import Mathlib.Tactic

/-!
# Recovery of the total degree and singleton colours

We use the adjacent-pair counts and the diagonal entries of the
three-colour Gram matrices. Instead of the rank-one gcd test in the
manuscript, we can use an equivalent singleton test on the good
colourings: a colour a is singleton exactly when some adjacent-pair
count e_ab is one and the product of the degree sum of a and the
scaled probability of (b,a,b) is one.

This avoids a matrix-rank computation in the graph-specific argument.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace GraphReconstruction

variable {n : ℕ} [Nontrivial (Fin n)]
variable {m : ℕ+}

theorem colourClass_eq_singleton_of_singletonColourAt
    {V C : Type*} [Fintype V] [DecidableEq V] {ξ : V → C} {v : V}
    (h : singletonColourAt ξ v) : colourClass ξ (ξ v) = {v} := by
  classical
  ext w
  rw [mem_colourClass,Finset.mem_singleton]
  exact ⟨h w,fun h' => congrArg ξ h'⟩

theorem neighbourColourCount_of_singleton (G : RootedGraph n)
    (ξ : VertexColouring n m) {v : Fin n} (h : singletonColourAt ξ v)
    (u : Fin n) :
    (neighbourColourCount G ξ u (ξ v) : ℝ) = walkEdgeIndicator G u v := by
  classical
  unfold neighbourColourCount
  rw [colourClass_eq_singleton_of_singletonColourAt h]
  by_cases ha : G.graph.val.Adj u v
  · have he : neighboursIn G.graph.val {v} u = {v} := by
      ext w
      simp only [mem_neighboursIn,Finset.mem_singleton]
      constructor
      · exact And.left
      · rintro rfl
        exact ⟨rfl,ha⟩
    simp [he,walkEdgeIndicator,ha]
  · have he : neighboursIn G.graph.val {v} u = ∅ := by
      ext w
      simp only [mem_neighboursIn,Finset.mem_singleton,Finset.notMem_empty,iff_false]
      rintro ⟨rfl,h'⟩
      exact ha h'
    simp [he,walkEdgeIndicator,ha]

theorem orderedColourEdges_eq_one_of_singleton_edge (G : RootedGraph n)
    (ξ : VertexColouring n m) {u v : Fin n} (ha : G.graph.val.Adj u v)
    (hu : singletonColourAt ξ u) (hv : singletonColourAt ξ v) :
    orderedColourEdges G ξ (ξ u) (ξ v) = 1 := by
  unfold orderedColourEdges
  rw [colourClass_eq_singleton_of_singletonColourAt hu,Finset.sum_singleton]
  have h := neighbourColourCount_of_singleton G ξ hv u
  rw [show walkEdgeIndicator G u v = 1 by simp [walkEdgeIndicator,ha]] at h
  exact_mod_cast h

theorem goodColouring_singletonEdge (G : RootedGraph n) (ξ : VertexColouring n m)
    (h : ¬ badReconstructionColouring G.graph.val ξ) :
    ∃ u v, G.graph.val.Adj u v ∧ singletonColourAt ξ u ∧ singletonColourAt ξ v := by
  by_contra hn
  exact h (Or.inr (Or.inl hn))

theorem goodColouring_uniqueNeighbourColour (G : RootedGraph n)
    (ξ : VertexColouring n m) (h : ¬ badReconstructionColouring G.graph.val ξ)
    (u : Fin n) : ∃ b, neighbourColourCount G ξ u b = 1 := by
  apply neighbourColourCount_exists_one G ξ u
  by_contra hn
  exact h (Or.inr (Or.inr (Or.inl ⟨u,hn⟩)))

theorem goodColouring_class_card_le_three (G : RootedGraph n)
    (ξ : VertexColouring n m) (h : ¬ badReconstructionColouring G.graph.val ξ)
    (a : Fin (m:ℕ)) : (colourClass ξ a).card ≤ 3 := by
  by_contra hn
  exact h (Or.inl ⟨a,by omega⟩)

/-- Equality of the short-word data, with words written as lists. -/
theorem listWordMass_eq_of_shortWordMass_eq (G H : RootedGraph n)
    (ξ η : VertexColouring n m)
    (h : ∀ (k : Fin 4) (a : InitialPath (Fin (m:ℕ)) k.val),
      stationaryColourWordMass G ξ a = stationaryColourWordMass H η a) :
    (∀ a, stationaryListWordMass G ξ a [] = stationaryListWordMass H η a []) ∧
    (∀ a b, stationaryListWordMass G ξ a [b] = stationaryListWordMass H η a [b]) ∧
    (∀ a b c, stationaryListWordMass G ξ a [b,c] = stationaryListWordMass H η a [b,c]) ∧
    (∀ a b c d, stationaryListWordMass G ξ a [b,c,d] =
      stationaryListWordMass H η a [b,c,d]) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a
    simpa only [stationaryColourWordMass_one] using h 0 (shortWordOne a)
  · intro a b
    simpa only [stationaryColourWordMass_two] using h 1 (shortWordTwo a b)
  · intro a b c
    simpa only [stationaryColourWordMass_three] using h 2 (shortWordThree a b c)
  · intro a b c d
    simpa only [stationaryColourWordMass_four] using h 3 (shortWordFour a b c d)

/-- A singleton-coloured edge in G shows that its total degree is at most
that of any graph H with the same two-colour probabilities. -/
theorem totalDegree_le_of_equal_pairMass (G H : RootedGraph n)
    (ξ η : VertexColouring n m)
    (hG : ¬ badReconstructionColouring G.graph.val ξ)
    (h : ∀ a b, stationaryListWordMass G ξ a [b] = stationaryListWordMass H η a [b]) :
    totalDegree G ≤ totalDegree H := by
  obtain ⟨u,v,ha,hu,hv⟩ := goodColouring_singletonEdge G ξ hG
  let p := stationaryListWordMass G ξ (ξ u) [ξ v]
  have hg : totalDegree G*p=1 := by
    dsimp [p]
    rw [scaledStationaryListWordMass_two,orderedColourEdges_eq_one_of_singleton_edge G ξ ha hu hv]
    norm_num
  have hh : totalDegree H*p=(orderedColourEdges H η (ξ u) (ξ v):ℝ) := by
    dsimp [p]
    rw [h,scaledStationaryListWordMass_two]
  have hp : 0 < p := by
    by_contra hn
    have hz := mul_nonpos_of_nonneg_of_nonpos (totalDegree_pos G).le (le_of_not_gt hn)
    linarith only [hg,hz]
  have hcount : 1 ≤ orderedColourEdges H η (ξ u) (ξ v) := by
    have hpos : 0 < (orderedColourEdges H η (ξ u) (ξ v):ℝ) := by
      rw [← hh]
      exact mul_pos (totalDegree_pos H) hp
    have hp' : 0 < orderedColourEdges H η (ξ u) (ξ v) := by exact_mod_cast hpos
    omega
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [hg,hh]
  exact_mod_cast hcount

theorem totalDegree_eq_of_equal_pairMass (G H : RootedGraph n)
    (ξ η : VertexColouring n m)
    (hG : ¬ badReconstructionColouring G.graph.val ξ)
    (hH : ¬ badReconstructionColouring H.graph.val η)
    (h : ∀ a b, stationaryListWordMass G ξ a [b] = stationaryListWordMass H η a [b]) :
    totalDegree G = totalDegree H :=
  le_antisymm (totalDegree_le_of_equal_pairMass G H ξ η hG h)
    (totalDegree_le_of_equal_pairMass H G η ξ hH (fun a b => (h a b).symm))

theorem orderedColourEdges_eq_of_equal_pairMass (G H : RootedGraph n)
    (ξ η : VertexColouring n m) (hd : totalDegree G=totalDegree H)
    (h : ∀ a b, stationaryListWordMass G ξ a [b] = stationaryListWordMass H η a [b]) :
    ∀ a b, orderedColourEdges G ξ a b=orderedColourEdges H η a b := by
  intro a b
  have he : (orderedColourEdges G ξ a b:ℝ)=(orderedColourEdges H η a b:ℝ) := by
    rw [← scaledStationaryListWordMass_two,← scaledStationaryListWordMass_two,hd,h]
  exact_mod_cast he

/-- The degree sum of a colour class. -/
noncomputable def colourDegreeSum (G : RootedGraph n) (ξ : VertexColouring n m)
    (a : Fin (m:ℕ)) : ℝ :=
  ∑ u ∈ colourClass ξ a, walkDegree G u

/-- The diagonal Gram entry of the word (b,a,b). -/
noncomputable def colourGramDiagonal (G : RootedGraph n) (ξ : VertexColouring n m)
    (a b : Fin (m:ℕ)) : ℝ :=
  totalDegree G * stationaryListWordMass G ξ b [a,b]

theorem colourDegreeSum_eq_of_equal_wordMass (G H : RootedGraph n)
    (ξ η : VertexColouring n m) (hd : totalDegree G=totalDegree H)
    (h : ∀ a, stationaryListWordMass G ξ a [] = stationaryListWordMass H η a []) :
    ∀ a, colourDegreeSum G ξ a=colourDegreeSum H η a := by
  intro a
  unfold colourDegreeSum
  rw [← scaledStationaryListWordMass_one,← scaledStationaryListWordMass_one,hd,h]

/-- If the ordered adjacent-pair count is one, exactly one vertex of the
first colour has a nonzero count, and that count is one. -/
theorem unitOrderedColourEdges_witness (G : RootedGraph n) (ξ : VertexColouring n m)
    (a b : Fin (m:ℕ)) (h : orderedColourEdges G ξ a b=1) :
    ∃ u ∈ colourClass ξ a, neighbourColourCount G ξ u b=1 ∧
      ∀ v ∈ colourClass ξ a, v≠u → neighbourColourCount G ξ v b=0 := by
  classical
  have hs : (∑ u ∈ colourClass ξ a, neighbourColourCount G ξ u b)=1 := h
  have hex : ∃ u ∈ colourClass ξ a, neighbourColourCount G ξ u b≠0 := by
    by_contra hn
    push_neg at hn
    have hz := Finset.sum_eq_zero hn
    omega
  obtain ⟨u,hu,hne⟩ := hex
  have hu' : neighbourColourCount G ξ u b ≤ 1 := by
    rw [← hs]
    exact Finset.single_le_sum (f := fun w => neighbourColourCount G ξ w b)
      (fun _ _ => Nat.zero_le _) hu
  have hone : neighbourColourCount G ξ u b=1 := by omega
  refine ⟨u,hu,hone,?_⟩
  intro v hv hne'
  have hv' : v ∈ (colourClass ξ a).erase u := Finset.mem_erase.mpr ⟨hne',hv⟩
  have herase := Finset.sum_erase_add (colourClass ξ a) (fun w => neighbourColourCount G ξ w b) hu
  rw [hone,hs] at herase
  have hz : (∑ w ∈ (colourClass ξ a).erase u, neighbourColourCount G ξ w b)=0 := by omega
  have hh := Finset.single_le_sum (f := fun w => neighbourColourCount G ξ w b)
    (fun _ _ => Nat.zero_le _) hv'
  rw [hz] at hh
  omega

theorem colourGramDiagonal_of_unit_count (G : RootedGraph n) (ξ : VertexColouring n m)
    (a b : Fin (m:ℕ)) {u : Fin n} (hu : u∈colourClass ξ a)
    (hc : neighbourColourCount G ξ u b=1)
    (hz : ∀ v ∈ colourClass ξ a, v≠u → neighbourColourCount G ξ v b=0) :
    colourGramDiagonal G ξ a b = (walkDegree G u)⁻¹ := by
  classical
  rw [colourGramDiagonal,scaledStationaryListWordMass_three]
  rw [Finset.sum_eq_single u]
  · simp only [neighbourColourProportion,hc,Nat.cast_one]
    field_simp [ne_of_gt (walkDegree_pos G u)]
  · intro v hv hvu
    simp [neighbourColourProportion,hz v hv hvu]
  · exact fun h => (h hu).elim

theorem colourDegreeSum_eq_degree_iff (G : RootedGraph n) (ξ : VertexColouring n m)
    (a : Fin (m:ℕ)) {u : Fin n} (hu : u∈colourClass ξ a) :
    colourDegreeSum G ξ a = walkDegree G u ↔ (colourClass ξ a).card=1 := by
  classical
  constructor
  · intro h
    have hsum := Finset.sum_erase_add (colourClass ξ a) (walkDegree G) hu
    change (∑ v ∈ (colourClass ξ a).erase u, walkDegree G v)+walkDegree G u =
      colourDegreeSum G ξ a at hsum
    rw [h] at hsum
    have hz : (∑ v ∈ (colourClass ξ a).erase u, walkDegree G v)=0 := by linarith
    have hempty : (colourClass ξ a).erase u=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have hle := Finset.single_le_sum (f := walkDegree G)
        (fun w _ => (walkDegree_pos G w).le) hv
      rw [hz] at hle
      exact (not_le_of_gt (walkDegree_pos G v)) hle
    have hc := Finset.card_erase_add_one hu
    rw [hempty,Finset.card_empty] at hc
    omega
  · intro h
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp h
    have he : u=v := by simpa [hv] using hu
    subst v
    simp [colourDegreeSum,hv]

/-- A direct singleton test, using only the probabilities of words of
length at most three and the recovered total degree. -/
theorem singletonColourClass_iff_unit_word_test (G : RootedGraph n)
    (ξ : VertexColouring n m) (hG : ¬ badReconstructionColouring G.graph.val ξ)
    (a : Fin (m:ℕ)) :
    (colourClass ξ a).card=1 ↔
      ∃ b, orderedColourEdges G ξ a b=1 ∧
        colourDegreeSum G ξ a*colourGramDiagonal G ξ a b=1 := by
  classical
  constructor
  · intro h
    obtain ⟨u,hu⟩ := Finset.card_eq_one.mp h
    obtain ⟨b,hb⟩ := goodColouring_uniqueNeighbourColour G ξ hG u
    have hu' : u∈colourClass ξ a := by simp [hu]
    refine ⟨b,by simp [orderedColourEdges,hu,hb],?_⟩
    rw [(colourDegreeSum_eq_degree_iff G ξ a hu').mpr h,
      colourGramDiagonal_of_unit_count G ξ a b hu' hb]
    · exact mul_inv_cancel₀ (ne_of_gt (walkDegree_pos G u))
    · intro v hv hvu
      exact (hvu (by simpa [hu] using hv)).elim
  · rintro ⟨b,hb,hprod⟩
    obtain ⟨u,hu,hc,hz⟩ := unitOrderedColourEdges_witness G ξ a b hb
    rw [colourGramDiagonal_of_unit_count G ξ a b hu hc hz] at hprod
    apply (colourDegreeSum_eq_degree_iff G ξ a hu).mp
    have hne := ne_of_gt (walkDegree_pos G u)
    field_simp [hne] at hprod
    linarith only [hprod]

/-- Step 1: the same short-word probabilities identify exactly the same
singleton colours in two good-coloured graphs. -/
theorem singletonColourClass_iff_of_equal_shortWordMass (G H : RootedGraph n)
    (ξ η : VertexColouring n m)
    (hG : ¬ badReconstructionColouring G.graph.val ξ)
    (hH : ¬ badReconstructionColouring H.graph.val η)
    (h : ∀ (k : Fin 4) (a : InitialPath (Fin (m:ℕ)) k.val),
      stationaryColourWordMass G ξ a=stationaryColourWordMass H η a) :
    ∀ a, (colourClass ξ a).card=1 ↔ (colourClass η a).card=1 := by
  obtain ⟨h1,h2,h3,_⟩ := listWordMass_eq_of_shortWordMass_eq G H ξ η h
  have hd := totalDegree_eq_of_equal_pairMass G H ξ η hG hH h2
  have he := orderedColourEdges_eq_of_equal_pairMass G H ξ η hd h2
  have hs := colourDegreeSum_eq_of_equal_wordMass G H ξ η hd h1
  have hg (a b : Fin (m:ℕ)) : colourGramDiagonal G ξ a b=colourGramDiagonal H η a b := by
    unfold colourGramDiagonal
    rw [hd,h3]
  intro a
  rw [singletonColourClass_iff_unit_word_test G ξ hG,
    singletonColourClass_iff_unit_word_test H η hH]
  simp_rw [he,hs,hg]

end GraphReconstruction
