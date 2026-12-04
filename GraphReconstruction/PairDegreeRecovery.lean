module

public import GraphReconstruction.PairDegreeAlgebra
public import GraphReconstruction.ReconstructionTypes
public import GraphReconstruction.WalkDegree
public import GraphReconstruction.ColouringConditions
import Mathlib.Tactic

/-!
# Degree matching for classes of size two

We recover the two degrees from the total degree and the weighted
singleton-neighbour intersections, up to a permutation preserving the
singleton-neighbour subsets. We also prove that equal-degree vertices
with the same singleton neighbours have identical outside neighbourhoods
when the colouring is good.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace GraphReconstruction



section OutsideNeighbours

variable {n : ℕ} [Nontrivial (Fin n)] {m : ℕ+}

/-- Equal degrees give equal numbers of neighbours outside a pair. -/
theorem outsidePairNeighbours_card_eq (G : RootedGraph n)
    (u v : Fin n) (h : walkDegree G u=walkDegree G v) :
    ((walkNeighbours G u).erase v).card=((walkNeighbours G v).erase u).card := by
  classical
  have hcard : (walkNeighbours G u).card=(walkNeighbours G v).card := by
    unfold walkDegree at h
    exact_mod_cast h
  by_cases ha : G.graph.val.Adj u v
  · have hu := Finset.card_erase_add_one ((mem_walkNeighbours G u v).mpr ha)
    have hv := Finset.card_erase_add_one ((mem_walkNeighbours G v u).mpr ha.symm)
    omega
  · rw [Finset.erase_eq_of_notMem (fun h' => ha ((mem_walkNeighbours G u v).mp h')),
      Finset.erase_eq_of_notMem (fun h' => ha ((mem_walkNeighbours G v u).mp h').symm)]
    exact hcard

private theorem mem_outsidePairNeighbours (G : RootedGraph n)
    (u v z : Fin n) :
    z∈(walkNeighbours G u).erase v ↔ z≠u ∧ z≠v ∧ G.graph.val.Adj u z := by
  classical
  rw [Finset.mem_erase,mem_walkNeighbours]
  constructor
  · rintro ⟨hz,ha⟩
    exact ⟨fun h => G.graph.val.loopless.irrefl u (h ▸ ha),hz,ha⟩
  · rintro ⟨_,hz,ha⟩
    exact ⟨hz,ha⟩

/-- If the colour agrees, the singleton neighbours agree, and the degrees
agree, the two vertices have identical neighbours outside the pair. -/
theorem goodPair_outsideNeighbours_eq (G : RootedGraph n)
    (ξ : VertexColouring n m) (hG : ¬badReconstructionColouring G.graph.val ξ)
    {u v : Fin n} (hne : u≠v) (hc : ξ u=ξ v)
    (hd : walkDegree G u=walkDegree G v)
    (hs : ∀ z, singletonColourAt ξ z → (G.graph.val.Adj u z ↔ G.graph.val.Adj v z)) :
    (walkNeighbours G u).erase v=(walkNeighbours G v).erase u := by
  classical
  let A := (walkNeighbours G u).erase v
  let B := (walkNeighbours G v).erase u
  let D := outsideNeighbourDifference G.graph.val u v
  have hsmall : D.card ≤ 1 := by
    by_contra h
    have hbad : badPairDifference G.graph.val ξ :=
      ⟨u,v,hne,hc,by change 2 ≤ D.card; omega,
        (sameSingletonNeighbours_iff_noSingletonDifference G.graph.val ξ hne hc).mp hs⟩
    exact hG (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hbad)))))
  have hD : D=(A\B)∪(B\A) := by
    ext z
    simp only [D,mem_outsideNeighbourDifference,Finset.mem_union,Finset.mem_sdiff,
      A,B,mem_outsidePairNeighbours]
    tauto
  have hcards : A.card=B.card := outsidePairNeighbours_card_eq G u v hd
  have hdiff : (A\B).card=(B\A).card :=
    Finset.card_sdiff_eq_card_sdiff_iff.mpr hcards
  have hdis : Disjoint (A\B) (B\A) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_sdiff.mp hz').1
  rw [hD,Finset.card_union_of_disjoint hdis] at hsmall
  have h0 : (A\B).card=0 := by omega
  have h0' : (B\A).card=0 := by omega
  apply Finset.Subset.antisymm
  · intro z hz
    by_contra hn
    have hm : z∈A\B := Finset.mem_sdiff.mpr ⟨hz,hn⟩
    rw [Finset.card_eq_zero.mp h0] at hm
    exact Finset.notMem_empty z hm
  · intro z hz
    by_contra hn
    have hm : z∈B\A := Finset.mem_sdiff.mpr ⟨hz,hn⟩
    rw [Finset.card_eq_zero.mp h0'] at hm
    exact Finset.notMem_empty z hm

/-- The outside adjacency indicators of such a pair agree at every
vertex other than the two vertices themselves. -/
theorem goodPair_outsideAdj_iff (G : RootedGraph n)
    (ξ : VertexColouring n m) (hG : ¬badReconstructionColouring G.graph.val ξ)
    {u v : Fin n} (hne : u≠v) (hc : ξ u=ξ v)
    (hd : walkDegree G u=walkDegree G v)
    (hs : ∀ z, singletonColourAt ξ z → (G.graph.val.Adj u z ↔ G.graph.val.Adj v z))
    (z : Fin n) (hzu : z≠u) (hzv : z≠v) :
    G.graph.val.Adj u z ↔ G.graph.val.Adj v z := by
  have he := goodPair_outsideNeighbours_eq G ξ hG hne hc hd hs
  have hh := congrArg (fun S : Finset (Fin n) => z∈S) he
  constructor
  · intro ha
    have hm : z∈(walkNeighbours G u).erase v :=
      (mem_outsidePairNeighbours G u v z).mpr ⟨hzu,hzv,ha⟩
    exact ((mem_outsidePairNeighbours G v u z).mp ((Iff.of_eq hh).mp hm)).2.2
  · intro ha
    have hm : z∈(walkNeighbours G v).erase u :=
      (mem_outsidePairNeighbours G v u z).mpr ⟨hzv,hzu,ha⟩
    exact ((mem_outsidePairNeighbours G u v z).mp ((Iff.of_eq hh).mpr hm)).2.2

end OutsideNeighbours

end GraphReconstruction
