module

public import GraphReconstruction.SmallFamilyMatching
import Mathlib.Tactic

/-!
# Recovering the singleton-neighbour sets of actual graphs

The singleton colours have already been identified in SingletonRecovery.
We express their neighbourhood subsets and the positive weighted
intersection sums using the actual short-word probabilities. We then
apply the small subset-family theorem to every colour class.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace GraphReconstruction

variable {n : ℕ} [Nontrivial (Fin n)] {m : ℕ+}

abbrev ColourVertices (ξ : VertexColouring n m) (a : Fin (m:ℕ)) :=
  ↥(colourClass ξ a)

noncomputable def singletonVertex (ξ : VertexColouring n m) (b : Fin (m:ℕ))
    (hb : (colourClass ξ b).card=1) : Fin n :=
  Classical.choose (Finset.card_eq_one.mp hb)

theorem colourClass_eq_singletonVertex (ξ : VertexColouring n m) (b : Fin (m:ℕ))
    (hb : (colourClass ξ b).card=1) :
    colourClass ξ b = {singletonVertex ξ b hb} :=
  Classical.choose_spec (Finset.card_eq_one.mp hb)

theorem singletonVertex_colour (ξ : VertexColouring n m) (b : Fin (m:ℕ))
    (hb : (colourClass ξ b).card=1) : ξ (singletonVertex ξ b hb)=b := by
  apply mem_colourClass.mp
  rw [colourClass_eq_singletonVertex ξ b hb]
  exact Finset.mem_singleton_self _

theorem singletonVertex_isSingleton (ξ : VertexColouring n m) (b : Fin (m:ℕ))
    (hb : (colourClass ξ b).card=1) : singletonColourAt ξ (singletonVertex ξ b hb) := by
  intro v hv
  rw [singletonVertex_colour ξ b hb] at hv
  have hm := mem_colourClass.mpr hv
  rw [colourClass_eq_singletonVertex ξ b hb] at hm
  exact Finset.mem_singleton.mp hm

theorem singletonVertex_eq (ξ : VertexColouring n m) {v : Fin n}
    (hv : singletonColourAt ξ v) :
    singletonVertex ξ (ξ v) (by rw [colourClass_eq_singleton_of_singletonColourAt hv]; simp) = v := by
  apply hv
  exact singletonVertex_colour _ _ _

/-- The vertices of colour a adjacent to the vertex of singleton colour b. -/
noncomputable def singletonNeighbourSubset (G : RootedGraph n) (ξ : VertexColouring n m)
    (a b : Fin (m:ℕ)) (hb : (colourClass ξ b).card=1) :
    Finset (ColourVertices ξ a) := by
  classical
  exact Finset.univ.filter (fun u => G.graph.val.Adj u.val (singletonVertex ξ b hb))

@[simp] theorem mem_singletonNeighbourSubset (G : RootedGraph n)
    (ξ : VertexColouring n m) (a b : Fin (m:ℕ)) (hb : (colourClass ξ b).card=1)
    (u : ColourVertices ξ a) :
    u∈singletonNeighbourSubset G ξ a b hb ↔
      G.graph.val.Adj u.val (singletonVertex ξ b hb) := by
  classical
  simp [singletonNeighbourSubset]

theorem neighbourColourCount_eq_singletonIndicator (G : RootedGraph n)
    (ξ : VertexColouring n m) (b : Fin (m:ℕ)) (hb : (colourClass ξ b).card=1)
    (u : Fin n) :
    (neighbourColourCount G ξ u b:ℝ)=walkEdgeIndicator G u (singletonVertex ξ b hb) := by
  have h := neighbourColourCount_of_singleton G ξ (singletonVertex_isSingleton ξ b hb) u
  rwa [singletonVertex_colour ξ b hb] at h

theorem singletonNeighbourSubset_card (G : RootedGraph n)
    (ξ : VertexColouring n m) (a b : Fin (m:ℕ)) (hb : (colourClass ξ b).card=1) :
    (singletonNeighbourSubset G ξ a b hb).card=orderedColourEdges G ξ a b := by
  classical
  have h : ((singletonNeighbourSubset G ξ a b hb).card:ℝ)=
      (orderedColourEdges G ξ a b:ℝ) := by
    unfold orderedColourEdges
    rw [Nat.cast_sum,← Finset.sum_coe_sort]
    simp_rw [neighbourColourCount_eq_singletonIndicator G ξ b hb]
    unfold singletonNeighbourSubset
    have he : (∑ u : ColourVertices ξ a,
      walkEdgeIndicator G u.val (singletonVertex ξ b hb)) =
      ((Finset.univ.filter (fun u : ColourVertices ξ a =>
        G.graph.val.Adj u.val (singletonVertex ξ b hb))).card:ℝ) := by
      unfold walkEdgeIndicator
      rw [← Finset.sum_filter]
      simp
    exact he.symm
  exact_mod_cast h

/-- The singleton-neighbour Gram entry is the positive weighted sum
over the intersection of the corresponding subsets. -/
theorem singletonNeighbourSubset_weightedIntersection (G : RootedGraph n)
    (ξ : VertexColouring n m) (a b c : Fin (m:ℕ))
    (hb : (colourClass ξ b).card=1) (hc : (colourClass ξ c).card=1) :
    weightedIntersection (fun u : ColourVertices ξ a => (walkDegree G u.val)⁻¹)
      (singletonNeighbourSubset G ξ a b hb) (singletonNeighbourSubset G ξ a c hc) =
      totalDegree G*stationaryListWordMass G ξ b [a,c] := by
  classical
  rw [scaledStationaryListWordMass_three,← Finset.sum_coe_sort]
  unfold weightedIntersection
  apply Finset.sum_congr rfl
  intro u _
  simp only [mem_singletonNeighbourSubset,neighbourColourProportion,
    neighbourColourCount_eq_singletonIndicator G ξ b hb,
    neighbourColourCount_eq_singletonIndicator G ξ c hc,walkEdgeIndicator]
  by_cases h₁ : G.graph.val.Adj u.val (singletonVertex ξ b hb) <;>
    by_cases h₂ : G.graph.val.Adj u.val (singletonVertex ξ c hc) <;>
    simp [h₁,h₂] <;> field_simp [ne_of_gt (walkDegree_pos G u.val)] <;> ring

theorem colourDegreeSum_eq_zero_iff (G : RootedGraph n) (ξ : VertexColouring n m)
    (a : Fin (m:ℕ)) : colourDegreeSum G ξ a=0 ↔ (colourClass ξ a).card=0 := by
  classical
  constructor
  · intro h
    by_contra hn
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
    have hh := Finset.single_le_sum (f := walkDegree G)
      (fun u _ => (walkDegree_pos G u).le) hv
    change walkDegree G v ≤ colourDegreeSum G ξ a at hh
    rw [h] at hh
    exact (not_le_of_gt (walkDegree_pos G v)) hh
  · intro h
    simp [colourDegreeSum,Finset.card_eq_zero.mp h]

/-- Each class of size three is covered by its singleton-neighbour sets. -/
theorem singletonNeighbourSubset_cover_triple (G : RootedGraph n)
    (ξ : VertexColouring n m) (hG : ¬badReconstructionColouring G.graph.val ξ)
    (a : Fin (m:ℕ)) (ha : (colourClass ξ a).card=3)
    (u : ColourVertices ξ a) :
    ∃ (b : Fin (m:ℕ)) (hb : (colourClass ξ b).card=1),
      u∈singletonNeighbourSubset G ξ a b hb := by
  obtain ⟨v,hv,huv⟩ := goodTriple_hasSingletonNeighbour G ξ hG a ha u.val u.property
  have hb : (colourClass ξ (ξ v)).card=1 := by
    rw [colourClass_eq_singleton_of_singletonColourAt hv]
    simp
  refine ⟨ξ v,hb,?_⟩
  rw [mem_singletonNeighbourSubset,singletonVertex_eq ξ hv]
  exact huv.symm

/-- The conclusion of Step 2 of Proposition 2.2 for the actual coloured
graphs. Each colour class has a bijection to the corresponding class
that preserves the adjacency to every singleton colour. -/
theorem colourClass_equiv_preserving_singletons (G H : RootedGraph n)
    (ξ η : VertexColouring n m)
    (hG : ¬badReconstructionColouring G.graph.val ξ)
    (hH : ¬badReconstructionColouring H.graph.val η)
    (h : ∀ (k : Fin 4) (a : InitialPath (Fin (m:ℕ)) k.val),
      stationaryColourWordMass G ξ a=stationaryColourWordMass H η a)
    (a : Fin (m:ℕ)) :
    ∃ e : ColourVertices ξ a ≃ ColourVertices η a,
      ∀ (b : Fin (m:ℕ)) (hb : (colourClass ξ b).card=1)
        (hb' : (colourClass η b).card=1) (u : ColourVertices ξ a),
        u∈singletonNeighbourSubset G ξ a b hb ↔
          e u∈singletonNeighbourSubset H η a b hb' := by
  classical
  obtain ⟨h1,h2,h3,_⟩ := listWordMass_eq_of_shortWordMass_eq G H ξ η h
  have hD := totalDegree_eq_of_equal_pairMass G H ξ η hG hH h2
  have hE := orderedColourEdges_eq_of_equal_pairMass G H ξ η hD h2
  have hS := colourDegreeSum_eq_of_equal_wordMass G H ξ η hD h1
  have hsing := singletonColourClass_iff_of_equal_shortWordMass G H ξ η hG hH h
  let I := {b : Fin (m:ℕ) // (colourClass ξ b).card=1}
  let U := ColourVertices ξ a
  let W := ColourVertices η a
  let S : I → Finset U := fun b => singletonNeighbourSubset G ξ a b.val b.property
  let T : I → Finset W := fun b =>
    singletonNeighbourSubset H η a b.val ((hsing b.val).mp b.property)
  have hc (b : I) : (S b).card=(T b).card := by
    dsimp [S,T]
    rw [singletonNeighbourSubset_card,singletonNeighbourSubset_card,hE]
  let w : U → ℝ := fun u => (walkDegree G u.val)⁻¹
  let z : W → ℝ := fun v => (walkDegree H v.val)⁻¹
  have hw (u : U) : 0 < w u := inv_pos.mpr (walkDegree_pos G u.val)
  have hz (v : W) : 0 < z v := inv_pos.mpr (walkDegree_pos H v.val)
  have hp (b c : I) : weightedIntersection w (S b) (S c)=
      weightedIntersection z (T b) (T c) := by
    dsimp [w,z,S,T]
    rw [singletonNeighbourSubset_weightedIntersection,singletonNeighbourSubset_weightedIntersection,hD,h3]
  have he (b c : I) : S b=S c ↔ T b=T c := by
    rw [← weightedIntersection_eq_iff hw,← weightedIntersection_eq_iff hz,
      hp b b,hp c c,hp b c]
  have hd (b c : I) : Disjoint (S b) (S c) ↔ Disjoint (T b) (T c) := by
    rw [← weightedIntersection_eq_zero_iff hw,← weightedIntersection_eq_zero_iff hz,hp b c]
  have hU : Fintype.card U ≤ 3 := by
    simpa only [U,Fintype.card_coe] using goodColouring_class_card_le_three G ξ hG a
  have hW : Fintype.card W ≤ 3 := by
    simpa only [W,Fintype.card_coe] using goodColouring_class_card_le_three H η hH a
  have hzero : Fintype.card U=0 ↔ Fintype.card W=0 := by
    change Fintype.card (ColourVertices ξ a)=0 ↔ Fintype.card (ColourVertices η a)=0
    rw [Fintype.card_coe,Fintype.card_coe,← colourDegreeSum_eq_zero_iff G ξ,
      ← colourDegreeSum_eq_zero_iff H η,hS]
  have hone : Fintype.card U=1 ↔ Fintype.card W=1 := by
    change Fintype.card (ColourVertices ξ a)=1 ↔ Fintype.card (ColourVertices η a)=1
    rw [Fintype.card_coe,Fintype.card_coe]
    exact hsing a
  have hex : ∃ e : U ≃ W, ∀ b u, u∈S b ↔ e u∈T b := by
    by_cases hsmall : Fintype.card U ≤ 1
    · have hcard : Fintype.card U=Fintype.card W := by
        rcases (show Fintype.card U=0 ∨ Fintype.card U=1 by omega) with h'|h'
        · exact h'.trans (hzero.mp h').symm
        · exact h'.trans (hone.mp h').symm
      exact small_subset_family_equiv S T hU hW hcard hc he hd
    · have hW' : 2 ≤ Fintype.card W := by
        by_contra hh
        rcases (show Fintype.card W=0 ∨ Fintype.card W=1 by omega) with h'|h'
        · exact hsmall (by rw [hzero.mpr h']; norm_num)
        · exact hsmall (by rw [hone.mpr h'])
      apply small_subset_family_recovery S T ⟨by omega,hU⟩ ⟨hW',hW⟩ hc he hd
      · intro hcard u
        have ha : (colourClass ξ a).card=3 := by simpa only [U,Fintype.card_coe] using hcard
        obtain ⟨b,hb,hu⟩ := singletonNeighbourSubset_cover_triple G ξ hG a ha u
        exact ⟨⟨b,hb⟩,hu⟩
      · intro hcard u
        have ha : (colourClass η a).card=3 := by simpa only [W,Fintype.card_coe] using hcard
        obtain ⟨b,hb,hu⟩ := singletonNeighbourSubset_cover_triple H η hH a ha u
        exact ⟨⟨b,(hsing b).mpr hb⟩,hu⟩
  obtain ⟨e,he⟩ := hex
  refine ⟨e,?_⟩
  intro b hb hb' u
  exact he (⟨b,hb⟩ : I) u

end GraphReconstruction
