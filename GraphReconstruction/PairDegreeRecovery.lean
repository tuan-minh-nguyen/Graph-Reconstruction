module

public import GraphReconstruction.SingletonNeighbourRecovery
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

section DegreeMatching

variable {U I : Type*} [Fintype U] [DecidableEq U]

private theorem weightedIntersection_singleton_self (w : U → ℝ) (u : U) :
    weightedIntersection w {u} {u}=w u := by
  classical
  unfold weightedIntersection
  rw [Finset.sum_eq_single u]
  · simp
  · intro v _ hv
    simp [hv]
  · simp

/-- A permutation of a two-element ground set preserving all the prescribed
subsets can match its two degrees whenever the observed degree sum and
weighted intersection entries agree, provided one subset is nonempty. -/
theorem two_vertex_degree_alignment
    (hU : Fintype.card U=2) (S : I → Finset U)
    (hS : ∃ i, (S i).Nonempty)
    (d d' : U → ℝ) (hd : ∀ u, 0<d u) (hd' : ∀ u, 0<d' u)
    (hs : (∑ u, d u)=∑ u, d' u)
    (hw : ∀ i j, weightedIntersection (fun u => (d u)⁻¹) (S i) (S j)=
      weightedIntersection (fun u => (d' u)⁻¹) (S i) (S j)) :
    ∃ e : Equiv.Perm U, (∀ i u, u∈S i ↔ e u∈S i) ∧ ∀ u, d u=d' (e u) := by
  classical
  obtain ⟨u,v,huv,huvSet⟩ := Finset.card_eq_two.mp
    (show (Finset.univ : Finset U).card=2 by simpa using hU)
  have hall (w : U) : w=u ∨ w=v := by
    have h : w∈(Finset.univ : Finset U) := Finset.mem_univ _
    simpa [huvSet] using h
  have hsum : d u+d v=d' u+d' v := by
    simpa only [huvSet,Finset.sum_pair huv] using hs
  by_cases hsingle : ∃ i, (S i).card=1
  · obtain ⟨i,hi⟩ := hsingle
    obtain ⟨w,he⟩ := Finset.card_eq_one.mp hi
    have hrec := hw i i
    rw [he,weightedIntersection_singleton_self,weightedIntersection_singleton_self] at hrec
    have hwdeg : d w=d' w := inv_injective hrec
    have hallDeg (x : U) : d x=d' x := by
      rcases hall w with rfl | rfl <;> rcases hall x with rfl | rfl <;>
        linarith only [hsum,hwdeg]
    exact ⟨Equiv.refl _,fun _ _ => Iff.rfl,hallDeg⟩
  · have hsets (i : I) : S i=∅ ∨ S i=Finset.univ := by
      have hcard : (S i).card ≤ 2 := (S i).card_le_univ.trans (by omega)
      have hne : (S i).card≠1 := fun h => hsingle ⟨i,h⟩
      rcases (show (S i).card=0 ∨ (S i).card=2 by omega) with h0|h2
      · exact Or.inl (Finset.card_eq_zero.mp h0)
      · exact Or.inr (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [h2,hU]))
    obtain ⟨i,hi⟩ := hS
    have he : S i=Finset.univ := (hsets i).resolve_left (fun h => by simp [h] at hi)
    have hrec := hw i i
    rw [he] at hrec
    simp only [weightedIntersection,Finset.mem_univ,true_and,if_true,huvSet,
      Finset.sum_pair huv] at hrec
    rcases degree_pair_unique (hd u) (hd v) (hd' u) (hd' v) hsum hrec with h|h
    · refine ⟨Equiv.refl _,fun _ _ => Iff.rfl,?_⟩
      intro w
      rcases hall w with rfl|rfl
      · exact h.1
      · exact h.2
    · refine ⟨Equiv.swap u v,?_,?_⟩
      · intro j w
        rcases hsets j with hj|hj <;> simp [hj]
      · intro w
        rcases hall w with rfl|rfl
        · simpa using h.1
        · simpa using h.2

end DegreeMatching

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
      ⟨u,v,hne,hc,by omega,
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
  simpa only [mem_outsidePairNeighbours,hzu,hzv,true_and] using (Iff.of_eq hh)

end OutsideNeighbours

end GraphReconstruction
