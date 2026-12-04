module

public import GraphReconstruction.CrossAdjacencyAlgebra
public import GraphReconstruction.PairDegreeRecovery
public import GraphReconstruction.SingletonNeighbourRecovery
import Mathlib.Tactic

/-!
# Matching actual colour classes and their degree weights

The class bijections are chosen to preserve all singleton-neighbour
subsets. For classes of size at most two they additionally match the
degrees. For a triple, we retain the equality of its weighted Gram
entries, which is the information required for the cross-adjacency
comparison.
-/

@[expose] public section

open Finset Function
open scoped BigOperators Matrix

namespace GraphReconstruction

variable {n : ℕ} [Nontrivial (Fin n)] {m : ℕ+}

abbrev SingletonColours (ξ : VertexColouring n m) :=
  {b : Fin (m:ℕ) // (colourClass ξ b).card=1}

noncomputable def classAnchorSets (G : RootedGraph n) (ξ : VertexColouring n m)
    (a : Fin (m:ℕ)) (b : SingletonColours ξ) : Finset (ColourVertices ξ a) :=
  singletonNeighbourSubset G ξ a b.val b.property

noncomputable def classDegreeWeight (G : RootedGraph n) (ξ : VertexColouring n m)
    (a : Fin (m:ℕ)) : ColourVertices ξ a → ℝ :=
  fun u => (walkDegree G u.val)⁻¹

theorem classDegreeWeight_pos (G : RootedGraph n) (ξ : VertexColouring n m)
    (a : Fin (m:ℕ)) (u : ColourVertices ξ a) : 0<classDegreeWeight G ξ a u :=
  inv_pos.mpr (walkDegree_pos G u.val)

theorem classAnchorSets_nonempty_pair (G : RootedGraph n) (ξ : VertexColouring n m)
    (hG : ¬badReconstructionColouring G.graph.val ξ)
    (a : Fin (m:ℕ)) (ha : Fintype.card (ColourVertices ξ a)=2) :
    ∃ b : SingletonColours ξ, (classAnchorSets G ξ a b).Nonempty := by
  classical
  have hc : (colourClass ξ a).card=2 := by simpa only [Fintype.card_coe] using ha
  obtain ⟨u,v,huv,hset⟩ := Finset.card_eq_two.mp hc
  have hu : u∈colourClass ξ a := by simp [hset]
  have hv : v∈colourClass ξ a := by simp [hset]
  have he : ξ u=ξ v := (mem_colourClass.mp hu).trans (mem_colourClass.mp hv).symm
  obtain ⟨z,hz,hadj⟩ := goodPair_hasOutsideSingleton G ξ hG huv he
  have hb : (colourClass ξ (ξ z)).card=1 := by
    rw [colourClass_eq_singleton_of_singletonColourAt hz]
    simp
  let b : SingletonColours ξ := ⟨ξ z,hb⟩
  refine ⟨b,?_⟩
  rcases hadj with h|h
  · refine ⟨⟨u,hu⟩,?_⟩
    change (⟨u,hu⟩ : ColourVertices ξ a)∈singletonNeighbourSubset G ξ a (ξ z) hb
    rw [mem_singletonNeighbourSubset,singletonVertex_eq ξ hz]
    exact h
  · refine ⟨⟨v,hv⟩,?_⟩
    change (⟨v,hv⟩ : ColourVertices ξ a)∈singletonNeighbourSubset G ξ a (ξ z) hb
    rw [mem_singletonNeighbourSubset,singletonVertex_eq ξ hz]
    exact h

/-- Transfer a weighted intersection across an equivalence preserving the
two prescribed subsets. -/
theorem weightedIntersection_congr_equiv
    {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (e : U ≃ W) (w : W → ℝ) (S T : Finset U) (S' T' : Finset W)
    (hS : ∀ u, u∈S ↔ e u∈S') (hT : ∀ u, u∈T ↔ e u∈T') :
    weightedIntersection (w ∘ e) S T=weightedIntersection w S' T' := by
  unfold weightedIntersection
  apply Fintype.sum_equiv e
  intro u
  simp only [Function.comp_apply, hS u, hT u]

/-- A matched class, with the degrees also matched when its size is at
most two. -/
structure MatchedColourClass (G H : RootedGraph n)
    (ξ η : VertexColouring n m) (a : Fin (m:ℕ)) where
  equiv : ColourVertices ξ a ≃ ColourVertices η a
  anchors : ∀ (b : Fin (m:ℕ)) (hb : (colourClass ξ b).card=1)
    (hb' : (colourClass η b).card=1) (u : ColourVertices ξ a),
    u∈singletonNeighbourSubset G ξ a b hb ↔
      equiv u∈singletonNeighbourSubset H η a b hb'
  smallDegrees : (colourClass ξ a).card≤2 →
    ∀ u : ColourVertices ξ a, walkDegree G u.val=walkDegree H (equiv u).val

/-- The actual short-word data determine matched classes with equal
individual degrees on classes of size at most two. -/
theorem exists_matchedColourClass (G H : RootedGraph n) (ξ η : VertexColouring n m)
    (hG : ¬badReconstructionColouring G.graph.val ξ)
    (hH : ¬badReconstructionColouring H.graph.val η)
    (h : ∀ (k : Fin 4) (a : InitialPath (Fin (m:ℕ)) k.val),
      stationaryColourWordMass G ξ a=stationaryColourWordMass H η a)
    (a : Fin (m:ℕ)) : Nonempty (MatchedColourClass G H ξ η a) := by
  classical
  obtain ⟨e,he⟩ := colourClass_equiv_preserving_singletons G H ξ η hG hH h a
  obtain ⟨h1,h2,h3,_⟩ := listWordMass_eq_of_shortWordMass_eq G H ξ η h
  have hD := totalDegree_eq_of_equal_pairMass G H ξ η hG hH h2
  have hS := colourDegreeSum_eq_of_equal_wordMass G H ξ η hD h1
  have hsing := singletonColourClass_iff_of_equal_shortWordMass G H ξ η hG hH h
  let U := ColourVertices ξ a
  let d : U → ℝ := fun u => walkDegree G u.val
  let d' : U → ℝ := fun u => walkDegree H (e u).val
  let S : SingletonColours ξ → Finset U := classAnchorSets G ξ a
  have hd (u : U) : 0<d u := walkDegree_pos G u.val
  have hd' (u : U) : 0<d' u := walkDegree_pos H (e u).val
  have hsum : (∑ u : U, d u)=∑ u : U, d' u := by
    calc
      _ = colourDegreeSum G ξ a := by
        simpa only [colourDegreeSum, d, U] using
          (Finset.sum_coe_sort (colourClass ξ a) (fun u => walkDegree G u))
      _ = colourDegreeSum H η a := hS a
      _ = ∑ v : ColourVertices η a, walkDegree H v.val := by
        unfold colourDegreeSum
        rw [← Finset.sum_coe_sort]
      _ = _ := (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
  have hw (b c : SingletonColours ξ) :
      weightedIntersection (fun u => (d u)⁻¹) (S b) (S c)=
      weightedIntersection (fun u => (d' u)⁻¹) (S b) (S c) := by
    let hb' := (hsing b.val).mp b.property
    let hc' := (hsing c.val).mp c.property
    calc
      _ = totalDegree G*stationaryListWordMass G ξ b.val [a,c.val] :=
        singletonNeighbourSubset_weightedIntersection G ξ a b.val c.val b.property c.property
      _ = totalDegree H*stationaryListWordMass H η b.val [a,c.val] := by rw [hD,h3]
      _ = weightedIntersection (fun v : ColourVertices η a => (walkDegree H v.val)⁻¹)
          (singletonNeighbourSubset H η a b.val hb') (singletonNeighbourSubset H η a c.val hc') :=
        (singletonNeighbourSubset_weightedIntersection H η a b.val c.val hb' hc').symm
      _ = _ := (weightedIntersection_congr_equiv e _ _ _ _ _
        (he b.val b.property hb') (he c.val c.property hc')).symm
  by_cases htwo : Fintype.card U=2
  · obtain ⟨p,hp,hdeg⟩ := two_vertex_degree_alignment htwo S
      (classAnchorSets_nonempty_pair G ξ hG a htwo) d d' hd hd' hsum hw
    refine ⟨⟨p.trans e,?_,?_⟩⟩
    · intro b hb hb' u
      exact (hp ⟨b,hb⟩ u).trans (he b hb hb' (p u))
    · intro _ u
      exact hdeg u
  · refine ⟨⟨e,he,?_⟩⟩
    intro hsmall u
    have hc : Fintype.card U≤1 := by
      have hh : Fintype.card U≤2 := by simpa only [U,Fintype.card_coe] using hsmall
      omega
    have hall (v : U) : v=u := Fintype.card_le_one_iff.mp hc v u
    have hu : (Finset.univ : Finset U)={u} := by
      ext v
      simp [hall v]
    simpa only [hu,Finset.sum_singleton] using hsum

end GraphReconstruction
