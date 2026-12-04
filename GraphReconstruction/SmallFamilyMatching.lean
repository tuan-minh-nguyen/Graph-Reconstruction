module

public import GraphReconstruction.SingletonRecovery
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Matching the singleton-neighbour subsets of a small colour class

We extend the existing three-vertex subset-family theorem to two
different finite types of size two or three. A class of size three is
required to be covered by its singleton-neighbour sets, as in (iv).
Padding to Fin 3 permits us to recover its cardinality first. Adding
the whole class to the two families then gives a bijection of the
actual vertices, including vertices not in any of the prescribed sets.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace GraphReconstruction

section SmallFamilies

variable {U W I : Type*} [Fintype U] [Fintype W]
  [DecidableEq U] [DecidableEq W]

private noncomputable def embedInThree (U : Type*) [Fintype U]
    (h : Fintype.card U ≤ 3) : U ↪ Fin 3 :=
  (Fintype.equivFin U).toEmbedding.trans
    ⟨fun i => ⟨i.val,i.isLt.trans_le h⟩,fun _ _ he => Fin.ext (congrArg (fun z : Fin 3 => z.val) he)⟩

private theorem mapped_subset_family_unique
    (S : I → Finset U) (T : I → Finset W)
    (hU : Fintype.card U ≤ 3) (hW : Fintype.card W ≤ 3)
    (hc : ∀ i, (S i).card=(T i).card)
    (he : ∀ i j, S i=S j ↔ T i=T j)
    (hd : ∀ i j, Disjoint (S i) (S j) ↔ Disjoint (T i) (T j)) :
    ∃ e : Equiv.Perm (Fin 3), ∀ i v,
      v∈(S i).map (embedInThree U hU) ↔ e v∈(T i).map (embedInThree W hW) := by
  classical
  apply three_vertex_subset_family_unique
  · intro i
    simpa only [Finset.card_map] using hc i
  · intro i j
    simpa only [Finset.map_inj] using he i j
  · intro i j
    simpa only [Finset.disjoint_map] using hd i j

private theorem class_card_le_of_cover
    (S : I → Finset U) (T : I → Finset W)
    (hU : Fintype.card U ≤ 3) (hW : Fintype.card W ≤ 3)
    (hc : ∀ i, (S i).card=(T i).card)
    (he : ∀ i j, S i=S j ↔ T i=T j)
    (hd : ∀ i j, Disjoint (S i) (S j) ↔ Disjoint (T i) (T j))
    (hcover : ∀ u : U, ∃ i, u∈S i) :
    Fintype.card U ≤ Fintype.card W := by
  classical
  let f := embedInThree U hU
  let g := embedInThree W hW
  obtain ⟨e,hequiv⟩ := mapped_subset_family_unique S T hU hW hc he hd
  have hsub : ((Finset.univ : Finset U).map f).map e.toEmbedding ⊆
      (Finset.univ : Finset W).map g := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨i,hi⟩ := hcover u
    have h := (hequiv i (f u)).mp (Finset.mem_map_of_mem f hi)
    obtain ⟨w,_,hw⟩ := Finset.mem_map.mp h
    exact Finset.mem_map.mpr ⟨w,Finset.mem_univ _,hw⟩
  have hh := Finset.card_le_card hsub
  simpa only [Finset.card_map,Finset.card_univ] using hh

/-- Families on sets of size two or three with the same cardinalities,
equality and disjointness relations determine the size of the ground set.
Coverage is only required when the ground set has three elements. -/
theorem small_subset_family_card_eq
    (S : I → Finset U) (T : I → Finset W)
    (hU : 2 ≤ Fintype.card U ∧ Fintype.card U ≤ 3)
    (hW : 2 ≤ Fintype.card W ∧ Fintype.card W ≤ 3)
    (hc : ∀ i, (S i).card=(T i).card)
    (he : ∀ i j, S i=S j ↔ T i=T j)
    (hd : ∀ i j, Disjoint (S i) (S j) ↔ Disjoint (T i) (T j))
    (hcoverU : Fintype.card U=3 → ∀ u : U, ∃ i, u∈S i)
    (hcoverW : Fintype.card W=3 → ∀ w : W, ∃ i, w∈T i) :
    Fintype.card U=Fintype.card W := by
  apply le_antisymm
  · by_cases h : Fintype.card U=3
    · exact class_card_le_of_cover S T hU.2 hW.2 hc he hd (hcoverU h)
    · omega
  · by_cases h : Fintype.card W=3
    · exact class_card_le_of_cover T S hW.2 hU.2
        (fun i => (hc i).symm) (fun i j => (he i j).symm)
        (fun i j => (hd i j).symm) (hcoverW h)
    · omega

/-- Once the ground-set sizes agree, include the entire ground sets in
the two families. The permutation of Fin 3 then restricts to a bijection
of the two original ground sets. -/
theorem small_subset_family_equiv
    (S : I → Finset U) (T : I → Finset W)
    (hU : Fintype.card U ≤ 3) (hW : Fintype.card W ≤ 3)
    (hcard : Fintype.card U=Fintype.card W)
    (hc : ∀ i, (S i).card=(T i).card)
    (he : ∀ i j, S i=S j ↔ T i=T j)
    (hd : ∀ i j, Disjoint (S i) (S j) ↔ Disjoint (T i) (T j)) :
    ∃ e : U ≃ W, ∀ i u, u∈S i ↔ e u∈T i := by
  classical
  let S' : Option I → Finset U := fun i => i.elim Finset.univ S
  let T' : Option I → Finset W := fun i => i.elim Finset.univ T
  have hc' (i : Option I) : (S' i).card=(T' i).card := by
    cases i with
    | none => exact hcard
    | some i => exact hc i
  have hunivS (i : I) : S i=Finset.univ ↔ (S i).card=Fintype.card U := by
    constructor
    · intro h
      simp [h]
    · intro h
      exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa [h])
  have hunivT (i : I) : T i=Finset.univ ↔ (T i).card=Fintype.card W := by
    constructor
    · intro h
      simp [h]
    · intro h
      exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa [h])
  have he' (i j : Option I) : S' i=S' j ↔ T' i=T' j := by
    cases i with
    | none =>
      cases j with
      | none => simp
      | some j =>
        change Finset.univ=S j ↔ Finset.univ=T j
        exact eq_comm.trans ((hunivS j).trans ((by rw [hc j,hcard] :
          (S j).card=Fintype.card U ↔ (T j).card=Fintype.card W).trans
          ((hunivT j).symm.trans eq_comm)))
    | some i =>
      cases j with
      | none =>
        change S i=Finset.univ ↔ T i=Finset.univ
        rw [hunivS,hunivT,hc,hcard]
      | some j => exact he i j
  have hzero (i : I) : S i=∅ ↔ T i=∅ := by
    rw [← Finset.card_eq_zero,← Finset.card_eq_zero,hc]
  have hd' (i j : Option I) : Disjoint (S' i) (S' j) ↔ Disjoint (T' i) (T' j) := by
    cases i with
    | none =>
      cases j with
      | none =>
        have hempty : (Finset.univ : Finset U)=∅ ↔ (Finset.univ : Finset W)=∅ := by
          rw [← Finset.card_eq_zero,← Finset.card_eq_zero,
            Finset.card_univ,Finset.card_univ,hcard]
        change Disjoint (⊤ : Finset U) ⊤ ↔ Disjoint (⊤ : Finset W) ⊤
        exact top_disjoint.trans (hempty.trans top_disjoint.symm)
      | some j =>
        change Disjoint (⊤ : Finset U) (S j) ↔ Disjoint (⊤ : Finset W) (T j)
        simpa only [top_disjoint,Finset.bot_eq_empty] using hzero j
    | some i =>
      cases j with
      | none =>
        change Disjoint (S i) (⊤ : Finset U) ↔ Disjoint (T i) (⊤ : Finset W)
        simpa only [disjoint_top,Finset.bot_eq_empty] using hzero i
      | some j => exact hd i j
  obtain ⟨e,h⟩ := mapped_subset_family_unique S' T' hU hW hc' he' hd'
  let f := embedInThree U hU
  let g := embedInThree W hW
  have hex (u : U) : ∃ w : W, g w=e (f u) := by
    have hm : f u∈(S' none).map f := Finset.mem_map_of_mem f (Finset.mem_univ _)
    obtain ⟨w,_,hw⟩ := Finset.mem_map.mp ((h none (f u)).mp hm)
    exact ⟨w,hw⟩
  let F : U → W := fun u => Classical.choose (hex u)
  have hF (u : U) : g (F u)=e (f u) := Classical.choose_spec (hex u)
  have hFi : Function.Injective F := by
    intro u v huv
    apply f.injective
    apply e.injective
    rw [← hF,← hF,huv]
  have hFs : Function.Surjective F := by
    intro w
    have hw : g w∈(T' none).map g := Finset.mem_map_of_mem g (Finset.mem_univ _)
    have hw' : e (e.symm (g w))∈(T' none).map g := by
      rw [e.apply_symm_apply]
      exact hw
    have hh : e.symm (g w)∈(S' none).map f :=
      (h none (e.symm (g w))).mpr hw'
    obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hh
    refine ⟨u,g.injective ?_⟩
    rw [hF,hu,e.apply_symm_apply]
  refine ⟨Equiv.ofBijective F ⟨hFi,hFs⟩,?_⟩
  intro i u
  change u∈S i ↔ F u∈T i
  rw [← Finset.mem_map' f,← Finset.mem_map' g,hF]
  exact h (some i) (f u)

/-- Both the cardinality and the simultaneous matching of the subsets in
Step 2, for ground sets of size two or three. -/
theorem small_subset_family_recovery
    (S : I → Finset U) (T : I → Finset W)
    (hU : 2 ≤ Fintype.card U ∧ Fintype.card U ≤ 3)
    (hW : 2 ≤ Fintype.card W ∧ Fintype.card W ≤ 3)
    (hc : ∀ i, (S i).card=(T i).card)
    (he : ∀ i j, S i=S j ↔ T i=T j)
    (hd : ∀ i j, Disjoint (S i) (S j) ↔ Disjoint (T i) (T j))
    (hcoverU : Fintype.card U=3 → ∀ u : U, ∃ i, u∈S i)
    (hcoverW : Fintype.card W=3 → ∀ w : W, ∃ i, w∈T i) :
    ∃ e : U ≃ W, ∀ i u, u∈S i ↔ e u∈T i :=
  small_subset_family_equiv S T hU.2 hW.2
    (small_subset_family_card_eq S T hU hW hc he hd hcoverU hcoverW) hc he hd

end SmallFamilies

section GoodColouring

variable {n : ℕ} [Nontrivial (Fin n)] {m : ℕ+}

/-- A vertex in a triple class has an outside neighbour, and every
nonempty outside-neighbour pattern has a singleton representative. -/
theorem goodTriple_outside_and_witness (G : RootedGraph n)
    (ξ : VertexColouring n m) (hG : ¬ badReconstructionColouring G.graph.val ξ)
    (a : Fin (m:ℕ)) (hc : (colourClass ξ a).card=3) :
    (∀ u∈colourClass ξ a, ∃ v, v∉colourClass ξ a ∧ G.graph.val.Adj u v) ∧
    (∀ z, z∉colourClass ξ a →
      (neighboursIn G.graph.val (colourClass ξ a) z).Nonempty →
      ∃ y, y∉colourClass ξ a ∧ singletonColourAt ξ y ∧
        neighboursIn G.graph.val (colourClass ξ a) y =
          neighboursIn G.graph.val (colourClass ξ a) z) := by
  classical
  let T := colourClass ξ a
  have hT : T∈(Finset.univ : Finset (Fin n)).powersetCard 3 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc⟩
  have hm : monochromatic ξ T := by
    intro u v hu hv
    exact ((mem_colourClass.mp hu).trans (mem_colourClass.mp hv).symm)
  constructor
  · intro u hu
    by_contra hn
    push_neg at hn
    have hbad : badTripleNoOutside G.graph.val T ξ :=
      ⟨hm,u,hu,fun v hv => by
        by_contra hvt
        exact hn v hvt hv⟩
    exact hG (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨T,hT,hbad⟩))))))
  · intro z hz hn
    by_contra hb
    have hbad : badTripleWitness G.graph.val T ξ := by
      refine ⟨hm,z,hz,hn,?_⟩
      intro y hy he hs
      exact hb ⟨y,hy,hs,he⟩
    exact hG (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨T,hT,hbad⟩))))))

/-- Each vertex in a class of size three has a singleton neighbour. -/
theorem goodTriple_hasSingletonNeighbour (G : RootedGraph n)
    (ξ : VertexColouring n m) (hG : ¬ badReconstructionColouring G.graph.val ξ)
    (a : Fin (m:ℕ)) (hc : (colourClass ξ a).card=3)
    (u : Fin n) (hu : u∈colourClass ξ a) :
    ∃ y, singletonColourAt ξ y ∧ G.graph.val.Adj y u := by
  obtain ⟨hout,hwit⟩ := goodTriple_outside_and_witness G ξ hG a hc
  obtain ⟨z,hz,hzu⟩ := hout u hu
  have hmem : u∈neighboursIn G.graph.val (colourClass ξ a) z :=
    (mem_neighboursIn _ _ _ _).mpr ⟨hu,hzu.symm⟩
  obtain ⟨y,_,hy,he⟩ := hwit z hz ⟨u,hmem⟩
  rw [← he] at hmem
  exact ⟨y,hy,(mem_neighboursIn _ _ _ _).mp hmem |>.2⟩

/-- In a good-coloured pair of vertices there is an outside singleton
neighbour of at least one of the vertices. -/
theorem goodPair_hasOutsideSingleton (G : RootedGraph n)
    (ξ : VertexColouring n m) (hG : ¬ badReconstructionColouring G.graph.val ξ)
    {u v : Fin n} (hne : u≠v) (he : ξ u=ξ v) :
    ∃ z, singletonColourAt ξ z ∧ (G.graph.val.Adj u z ∨ G.graph.val.Adj v z) := by
  classical
  by_contra hn
  have hb : badPairOutside G.graph.val ξ := by
    refine ⟨u,v,hne,he,?_⟩
    intro z hz hs
    exact hn ⟨z,hs,((mem_outsideNeighbourUnion _ _ _ _).mp hz).2.2⟩
  exact hG (Or.inr (Or.inr (Or.inr (Or.inl hb))))

end GoodColouring

end GraphReconstruction
