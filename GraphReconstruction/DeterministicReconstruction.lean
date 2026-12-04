module

public import GraphReconstruction.InternalAdjacencyAlgebra
public import GraphReconstruction.CrossAdjacencyRecovery
public import GraphReconstruction.UpperBoundRisk
import Mathlib.Tactic

/-!
# Proposition 2.2

We recover the edges inside each colour class from its ordered edge
count and the internal degrees of vertices with unique singleton
neighbour sets. The internal permutations preserve all outside
adjacencies. Combining these permutations with the matched colour
classes gives an isomorphism of the two graphs.
-/

@[expose] public section

open Finset Function
open scoped BigOperators

namespace GraphReconstruction

variable {n : ℕ} [Nontrivial (Fin n)] {m : ℕ+}

noncomputable def internalBoolAdjacency (G : RootedGraph n) (ξ : VertexColouring n m)
    (a : Fin (m:ℕ)) : ColourVertices ξ a → ColourVertices ξ a → Bool :=
  fun u v => @decide (G.graph.val.Adj u.val v.val) (Classical.propDecidable _)

theorem internalBoolAdjacency_symm (G : RootedGraph n) (ξ : VertexColouring n m)
    (a : Fin (m:ℕ)) (u v : ColourVertices ξ a) :
    internalBoolAdjacency G ξ a u v=internalBoolAdjacency G ξ a v u := by
  classical
  unfold internalBoolAdjacency
  rw [G.graph.val.adj_comm u.val v.val]

theorem internalBoolAdjacency_diag (G : RootedGraph n) (ξ : VertexColouring n m)
    (a : Fin (m:ℕ)) (u : ColourVertices ξ a) :
    internalBoolAdjacency G ξ a u u=false := by
  classical
  simp [internalBoolAdjacency,G.graph.val.loopless.irrefl]

theorem internalBoolAdjacency_degree (G : RootedGraph n) (ξ : VertexColouring n m)
    (a : Fin (m:ℕ)) (u : ColourVertices ξ a) :
    boolAdjDegree (internalBoolAdjacency G ξ a) u=neighbourColourCount G ξ u.val a := by
  classical
  have h : (boolAdjDegree (internalBoolAdjacency G ξ a) u:ℝ)=
      (neighbourColourCount G ξ u.val a:ℝ) := by
    rw [neighbourColourCount_eq_sum_class]
    unfold boolAdjDegree
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v _
    by_cases ha : G.graph.val.Adj u.val v.val <;>
      simp [internalBoolAdjacency,walkEdgeIndicator,ha]
  exact_mod_cast h

theorem internalBoolAdjacency_total (G : RootedGraph n) (ξ : VertexColouring n m)
    (a : Fin (m:ℕ)) :
    boolAdjTotal (internalBoolAdjacency G ξ a)=orderedColourEdges G ξ a a := by
  unfold boolAdjTotal orderedColourEdges
  simp_rw [internalBoolAdjacency_degree]
  exact Finset.sum_coe_sort (colourClass ξ a) (fun u => neighbourColourCount G ξ u a)

theorem boolAdjDegree_relabel {U W : Type*} [Fintype U] [Fintype W]
    (e : U ≃ W) (A : W → W → Bool) (u : U) :
    boolAdjDegree (fun v w => A (e v) (e w)) u=boolAdjDegree A (e u) := by
  unfold boolAdjDegree
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem boolAdjTotal_relabel {U W : Type*} [Fintype U] [Fintype W]
    (e : U ≃ W) (A : W → W → Bool) :
    boolAdjTotal (fun v w => A (e v) (e w))=boolAdjTotal A := by
  unfold boolAdjTotal
  simp_rw [boolAdjDegree_relabel]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- The outside degree counts are already matched, by Step 4. -/
theorem matched_outsideColourCount_eq (G H : RootedGraph n)
    (ξ η : VertexColouring n m)
    (hG : ¬badReconstructionColouring G.graph.val ξ)
    (hH : ¬badReconstructionColouring H.graph.val η)
    (h : ∀ (k : Fin 4) (a : InitialPath (Fin (m:ℕ)) k.val),
      stationaryColourWordMass G ξ a=stationaryColourWordMass H η a)
    (e : ∀ a, MatchedColourClass G H ξ η a)
    (a b : Fin (m:ℕ)) (hab : a≠b) (u : ColourVertices ξ a) :
    neighbourColourCount G ξ u.val b =
      neighbourColourCount H η ((e a).equiv u).val b := by
  classical
  have he : (neighbourColourCount G ξ u.val b:ℝ)=
      (neighbourColourCount H η ((e a).equiv u).val b:ℝ) := by
    rw [neighbourColourCount_eq_sum_class,neighbourColourCount_eq_sum_class]
    apply Fintype.sum_equiv (e b).equiv
    intro v
    have ha := matchedColourClass_crossAdjacency G H ξ η hG hH h a b hab (e a) (e b) u v
    unfold walkEdgeIndicator
    by_cases hp : G.graph.val.Adj u.val v.val
    · simp [hp,ha.mp hp]
    · have hn : ¬H.graph.val.Adj ((e a).equiv u).val ((e b).equiv v).val :=
        fun hh => hp (ha.mpr hh)
      simp [hp,hn]
  exact_mod_cast he

/-- Equal total degrees and equal counts of outside neighbours determine
the number of internal neighbours of a matched vertex. -/
theorem matched_insideColourCount_eq (G H : RootedGraph n)
    (ξ η : VertexColouring n m)
    (hG : ¬badReconstructionColouring G.graph.val ξ)
    (hH : ¬badReconstructionColouring H.graph.val η)
    (h : ∀ (k : Fin 4) (a : InitialPath (Fin (m:ℕ)) k.val),
      stationaryColourWordMass G ξ a=stationaryColourWordMass H η a)
    (e : ∀ a, MatchedColourClass G H ξ η a)
    (a : Fin (m:ℕ)) (u : ColourVertices ξ a)
    (hd : walkDegree G u.val=walkDegree H ((e a).equiv u).val) :
    neighbourColourCount G ξ u.val a =
      neighbourColourCount H η ((e a).equiv u).val a := by
  classical
  have hdeg : (walkNeighbours G u.val).card=
      (walkNeighbours H ((e a).equiv u).val).card := by
    unfold walkDegree at hd
    exact_mod_cast hd
  let f : Fin (m:ℕ) → ℕ := neighbourColourCount G ξ u.val
  let g : Fin (m:ℕ) → ℕ := neighbourColourCount H η ((e a).equiv u).val
  have ht : (∑ b, f b)=∑ b, g b := by
    dsimp [f,g]
    rw [neighbourColourCount_sum,neighbourColourCount_sum,hdeg]
  have hs : (∑ b ∈ (Finset.univ : Finset (Fin (m:ℕ))).erase a,f b)=
      ∑ b ∈ (Finset.univ : Finset (Fin (m:ℕ))).erase a,g b := by
    apply Finset.sum_congr rfl
    intro b hb
    exact matched_outsideColourCount_eq G H ξ η hG hH h e a b
      (Ne.symm (Finset.mem_erase.mp hb).1) u
  have hf := Finset.sum_erase_add (Finset.univ : Finset (Fin (m:ℕ))) f (Finset.mem_univ a)
  have hg := Finset.sum_erase_add (Finset.univ : Finset (Fin (m:ℕ))) g (Finset.mem_univ a)
  change f a=g a
  omega

/-- On a triple class, equal singleton-neighbour sets imply equal
adjacency to every vertex of a different colour. -/
theorem triple_sameAnchors_outsideAdj (G : RootedGraph n)
    (ξ : VertexColouring n m) (hG : ¬badReconstructionColouring G.graph.val ξ)
    (a : Fin (m:ℕ)) (h3 : (colourClass ξ a).card=3)
    (u v : ColourVertices ξ a)
    (hp : singletonNeighbourColours (classAnchorSets G ξ a) u=
      singletonNeighbourColours (classAnchorSets G ξ a) v)
    (z : Fin n) (hz : ξ z≠a) :
    G.graph.val.Adj u.val z ↔ G.graph.val.Adj v.val z := by
  classical
  let T := colourClass ξ a
  by_cases hne : (neighboursIn G.graph.val T z).Nonempty
  · obtain ⟨_,hwit⟩ := goodTriple_outside_and_witness G ξ hG a h3
    obtain ⟨y,_,hy,he⟩ := hwit z (fun h => hz (mem_colourClass.mp h)) hne
    have hb : (colourClass ξ (ξ y)).card=1 := by
      rw [colourClass_eq_singleton_of_singletonColourAt hy]
      simp
    have hsame := (singletonNeighbourColours_eq_iff (classAnchorSets G ξ a) u v).mp hp
      (⟨ξ y,hb⟩ : SingletonColours ξ)
    change u∈singletonNeighbourSubset G ξ a (ξ y) hb ↔
      v∈singletonNeighbourSubset G ξ a (ξ y) hb at hsame
    rw [mem_singletonNeighbourSubset,mem_singletonNeighbourSubset,singletonVertex_eq ξ hy] at hsame
    have hAdj (w : ColourVertices ξ a) :
        G.graph.val.Adj w.val y ↔ G.graph.val.Adj w.val z := by
      have hh := Iff.of_eq (congrArg (fun s : Finset (Fin n) => w.val∈s) he)
      simp only [mem_neighboursIn,w.property,true_and] at hh
      exact (G.graph.val.adj_comm _ _).trans (hh.trans (G.graph.val.adj_comm _ _))
    exact (hAdj u).symm.trans (hsame.trans (hAdj v))
  · have hnot (w : ColourVertices ξ a) : ¬G.graph.val.Adj w.val z := by
      intro ha
      exact hne ⟨w.val,(mem_neighboursIn _ _ _ _).mpr ⟨w.property,ha.symm⟩⟩
    simp [hnot u,hnot v]

/-- The individual degrees on a triple are determined for the vertices
whose singleton-neighbour set occurs only once. -/
theorem matched_uniqueAnchor_degree_eq (G H : RootedGraph n)
    (ξ η : VertexColouring n m)
    (hG : ¬badReconstructionColouring G.graph.val ξ)
    (hH : ¬badReconstructionColouring H.graph.val η)
    (h : ∀ (k : Fin 4) (a : InitialPath (Fin (m:ℕ)) k.val),
      stationaryColourWordMass G ξ a=stationaryColourWordMass H η a)
    (a : Fin (m:ℕ)) (h3 : (colourClass ξ a).card=3)
    (e : MatchedColourClass G H ξ η a) (u : ColourVertices ξ a)
    (hu : ∀ v, singletonNeighbourColours (classAnchorSets G ξ a) v=
      singletonNeighbourColours (classAnchorSets G ξ a) u → v=u) :
    walkDegree G u.val=walkDegree H (e.equiv u).val := by
  classical
  obtain ⟨_,h2,h3word,_⟩ := listWordMass_eq_of_shortWordMass_eq G H ξ η h
  have hD := totalDegree_eq_of_equal_pairMass G H ξ η hG hH h2
  have hsing := singletonColourClass_iff_of_equal_shortWordMass G H ξ η hG hH h
  let S := classAnchorSets G ξ a
  let w := classDegreeWeight G ξ a
  let z := classDegreeWeight H η a ∘ e.equiv
  have hcover (v : ColourVertices ξ a) : ∃ i : SingletonColours ξ, v∈S i := by
    obtain ⟨b,hb,hv⟩ := singletonNeighbourSubset_cover_triple G ξ hG a h3 v
    exact ⟨⟨b,hb⟩,hv⟩
  have hgram (i j : SingletonColours ξ) :
      weightedIntersection w (S i) (S j)=weightedIntersection z (S i) (S j) := by
    let hi := (hsing i.val).mp i.property
    let hj := (hsing j.val).mp j.property
    calc
      _ = totalDegree G*stationaryListWordMass G ξ i.val [a,j.val] :=
        singletonNeighbourSubset_weightedIntersection G ξ a i.val j.val i.property j.property
      _ = totalDegree H*stationaryListWordMass H η i.val [a,j.val] := by rw [hD,h3word]
      _ = weightedIntersection (classDegreeWeight H η a)
          (singletonNeighbourSubset H η a i.val hi) (singletonNeighbourSubset H η a j.val hj) :=
        (singletonNeighbourSubset_weightedIntersection H η a i.val j.val hi hj).symm
      _ = _ := (weightedIntersection_congr_equiv e.equiv _ _ _ _ _
        (e.anchors i.val i.property hi) (e.anchors j.val j.property hj)).symm
  have hweights := uniqueNeighbourColourSet_weight_eq S w z
    (by simp [Fintype.card_coe,h3]) hcover hgram u hu
  exact inv_injective hweights

/-- Step 5. The matching inside a colour class can be adjusted by a
permutation that preserves all its outside adjacencies. -/
theorem matchedColourClass_internal_permutation (G H : RootedGraph n)
    (ξ η : VertexColouring n m)
    (hG : ¬badReconstructionColouring G.graph.val ξ)
    (hH : ¬badReconstructionColouring H.graph.val η)
    (h : ∀ (k : Fin 4) (a : InitialPath (Fin (m:ℕ)) k.val),
      stationaryColourWordMass G ξ a=stationaryColourWordMass H η a)
    (e : ∀ a, MatchedColourClass G H ξ η a)
    (a : Fin (m:ℕ)) :
    ∃ p : Equiv.Perm (ColourVertices ξ a),
      (∀ (u : ColourVertices ξ a) (z : Fin n), ξ z≠a →
        (G.graph.val.Adj u.val z ↔ G.graph.val.Adj (p u).val z)) ∧
      (∀ u v : ColourVertices ξ a,
        G.graph.val.Adj u.val v.val ↔
          H.graph.val.Adj ((e a).equiv (p u)).val ((e a).equiv (p v)).val) := by
  classical
  let U := ColourVertices ξ a
  let A := internalBoolAdjacency G ξ a
  let B : U → U → Bool := fun u v => internalBoolAdjacency H η a
    ((e a).equiv u) ((e a).equiv v)
  have hAs : ∀ u v, A u v=A v u := internalBoolAdjacency_symm G ξ a
  have hBs : ∀ u v, B u v=B v u := fun u v => internalBoolAdjacency_symm H η a _ _
  have hAd : ∀ u, A u u=false := internalBoolAdjacency_diag G ξ a
  have hBd : ∀ u, B u u=false := fun u => internalBoolAdjacency_diag H η a _
  obtain ⟨_,h2,_,_⟩ := listWordMass_eq_of_shortWordMass_eq G H ξ η h
  have hD := totalDegree_eq_of_equal_pairMass G H ξ η hG hH h2
  have hE := orderedColourEdges_eq_of_equal_pairMass G H ξ η hD h2
  have htotal : boolAdjTotal A=boolAdjTotal B := by
    dsimp [A,B]
    rw [boolAdjTotal_relabel,internalBoolAdjacency_total,internalBoolAdjacency_total,hE]
  have hU : Fintype.card U≤3 := by
    simpa only [U,Fintype.card_coe] using goodColouring_class_card_le_three G ξ hG a
  by_cases hthree : Fintype.card U=3
  · have h3 : (colourClass ξ a).card=3 := by simpa only [U,Fintype.card_coe] using hthree
    let profile := singletonNeighbourColours (classAnchorSets G ξ a)
    have hdeg (u : U) (hu : ∀ v, profile v=profile u → v=u) :
        boolAdjDegree A u=boolAdjDegree B u := by
      dsimp [A,B]
      rw [boolAdjDegree_relabel,internalBoolAdjacency_degree,internalBoolAdjacency_degree]
      apply matched_insideColourCount_eq G H ξ η hG hH h e a u
      exact matched_uniqueAnchor_degree_eq G H ξ η hG hH h a h3 (e a) u hu
    obtain ⟨p,hp,hAdj⟩ := three_vertex_internal_matching hthree A B profile
      hAs hBs hAd hBd htotal hdeg
    refine ⟨p,?_,?_⟩
    · intro u z hz
      exact triple_sameAnchors_outsideAdj G ξ hG a h3 u (p u) (hp u).symm z hz
    · intro u v
      have hh := hAdj u v
      change internalBoolAdjacency G ξ a u v=
        internalBoolAdjacency H η a ((e a).equiv (p u)) ((e a).equiv (p v)) at hh
      by_cases h₁ : G.graph.val.Adj u.val v.val <;>
        by_cases h₂ : H.graph.val.Adj ((e a).equiv (p u)).val ((e a).equiv (p v)).val <;>
        simp_all [internalBoolAdjacency]
  · have hsmall : Fintype.card U≤2 := by omega
    have he := small_internal_adjacency_eq hsmall A B hAs hBs hAd hBd htotal
    refine ⟨Equiv.refl U,fun _ _ _ => Iff.rfl,?_⟩
    intro u v
    have hh := congrFun (congrFun he u) v
    change internalBoolAdjacency G ξ a u v=
      internalBoolAdjacency H η a ((e a).equiv u) ((e a).equiv v) at hh
    change G.graph.val.Adj u.val v.val ↔ H.graph.val.Adj ((e a).equiv u).val ((e a).equiv v).val
    by_cases h₁ : G.graph.val.Adj u.val v.val <;>
      by_cases h₂ : H.graph.val.Adj ((e a).equiv u).val ((e a).equiv v).val <;>
      simp_all [internalBoolAdjacency]

/-- Decompose the vertex set into its colour classes. -/
def splitColourVertices (ξ : VertexColouring n m) :
    Fin n ≃ (Σ a : Fin (m:ℕ), ColourVertices ξ a) where
  toFun u := ⟨ξ u,⟨u,mem_colourClass.mpr rfl⟩⟩
  invFun u := u.2.val
  left_inv _ := rfl
  right_inv u := by
    rcases u with ⟨a,u⟩
    have h : ξ u.val=a := mem_colourClass.mp u.property
    rcases u with ⟨u,hu⟩
    dsimp at h
    subst a
    rfl

/-- Proposition 2.2: the probabilities of words of length at most four
determine the isomorphism class, on the good-colouring event. -/
theorem shortWordDataDeterminesGraph (n : ℕ) [Nontrivial (Fin n)] (m : ℕ+) :
    ShortWordDataDeterminesGraph n m := by
  classical
  intro G H ξ η hG hH h
  let e : ∀ a, MatchedColourClass G H ξ η a := fun a =>
    Classical.choice (exists_matchedColourClass G H ξ η hG hH h a)
  have hex (a : Fin (m:ℕ)) := matchedColourClass_internal_permutation G H ξ η hG hH h e a
  let p : ∀ a, Equiv.Perm (ColourVertices ξ a) := fun a => Classical.choose (hex a)
  have hp (a : Fin (m:ℕ)) := Classical.choose_spec (hex a)
  let f : Fin n ≃ Fin n := (splitColourVertices ξ).trans
    ((Equiv.sigmaCongrRight (fun a => (p a).trans (e a).equiv)).trans
      (splitColourVertices η).symm)
  have hmap (a : Fin (m:ℕ)) (u : ColourVertices ξ a) :
      f u.val=((e a).equiv (p a u)).val := by
    have hh : splitColourVertices ξ u.val=⟨a,u⟩ :=
      (splitColourVertices ξ).apply_symm_apply ⟨a,u⟩
    unfold f
    simp only [Equiv.trans_apply,hh]
    rfl
  apply isoClass_eq_iff.mpr
  refine ⟨{toEquiv:=f,map_rel_iff':=?_}⟩
  intro u v
  let a := ξ u
  let b := ξ v
  let u' : ColourVertices ξ a := ⟨u,mem_colourClass.mpr rfl⟩
  let v' : ColourVertices ξ b := ⟨v,mem_colourClass.mpr rfl⟩
  change H.graph.val.Adj (f u'.val) (f v'.val) ↔ G.graph.val.Adj u'.val v'.val
  by_cases hab : a=b
  · have he : ξ u=ξ v := hab
    change H.graph.val.Adj (f u) (f v) ↔ G.graph.val.Adj u v
    have hv : v∈colourClass ξ (ξ u) := mem_colourClass.mpr he.symm
    have hh := (hp (ξ u)).2 (⟨u,mem_colourClass.mpr rfl⟩ : ColourVertices ξ (ξ u))
      (⟨v,hv⟩ : ColourVertices ξ (ξ u))
    have hmapv : f v=((e (ξ u)).equiv (p (ξ u) ⟨v,hv⟩)).val :=
      hmap (ξ u) (⟨v,hv⟩ : ColourVertices ξ (ξ u))
    have hmapu : f u=((e (ξ u)).equiv (p (ξ u) ⟨u,mem_colourClass.mpr rfl⟩)).val :=
      hmap (ξ u) (⟨u,mem_colourClass.mpr rfl⟩ : ColourVertices ξ (ξ u))
    rw [hmapu,hmapv]
    exact hh.symm
  · rw [hmap,hmap]
    have h₁ : ξ v'.val≠a := fun hh => hab (hh.symm.trans (mem_colourClass.mp v'.property))
    have h₂ : ξ (p a u').val≠b := fun hh => hab ((mem_colourClass.mp (p a u').property).symm.trans hh)
    have hc : G.graph.val.Adj u'.val v'.val ↔ G.graph.val.Adj (p a u').val v'.val :=
      (hp a).1 u' v'.val h₁
    have hd : G.graph.val.Adj (p a u').val v'.val ↔
        G.graph.val.Adj (p a u').val (p b v').val :=
      (G.graph.val.adj_comm _ _).trans
        (((hp b).1 v' (p a u').val h₂).trans (G.graph.val.adj_comm _ _))
    have hf := matchedColourClass_crossAdjacency G H ξ η hG hH h a b hab (e a) (e b)
      (p a u') (p b v')
    exact (hc.trans (hd.trans hf)).symm

end GraphReconstruction
