module

public import GraphReconstruction.MatchedClasses
public import GraphReconstruction.PairDegreeRecovery
import Mathlib.Tactic

/-!
# Recovery of all edges joining different colours

We identify the test pairings with the stationary probabilities of
words of lengths two, three and four. We then apply the matrix
comparison to the actual matched colour classes. The outside columns
of triples are supplied by (iv), and the indistinguishable pairs
have identical outside neighbourhoods by (iii).
-/

@[expose] public section

open Finset Function
open scoped BigOperators Matrix

namespace GraphReconstruction

variable {n : ℕ} [Nontrivial (Fin n)] {m : ℕ+}

noncomputable def classAdjacencyMatrix (G : RootedGraph n) (ξ : VertexColouring n m)
    (a b : Fin (m:ℕ)) : Matrix (ColourVertices ξ a) (ColourVertices ξ b) ℝ :=
  Matrix.of (fun u v => walkEdgeIndicator G u.val v.val)

theorem neighbourColourCount_eq_sum_class (G : RootedGraph n)
    (ξ : VertexColouring n m) (u : Fin n) (a : Fin (m:ℕ)) :
    (neighbourColourCount G ξ u a:ℝ)=
      ∑ v : ColourVertices ξ a, walkEdgeIndicator G u v.val := by
  rw [neighbourColourCount_eq_sum,Finset.sum_coe_sort]
  unfold colourClass
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> rfl

theorem classTest_some_eq_proportion (G : RootedGraph n) (ξ : VertexColouring n m)
    (a : Fin (m:ℕ)) (b : SingletonColours ξ) (u : ColourVertices ξ a) :
    classTest (classDegreeWeight G ξ a) (classAnchorSets G ξ a) (some b) u =
      neighbourColourProportion G ξ u.val b.val := by
  classical
  unfold neighbourColourProportion
  rw [neighbourColourCount_eq_singletonIndicator G ξ b.val b.property]
  by_cases ha : G.graph.val.Adj u.val (singletonVertex ξ b.val b.property)
  · simp [classTest,classDegreeWeight,classSubsetIndicator,classAnchorSets,ha,
      walkEdgeIndicator,one_div]
  · simp [classTest,classDegreeWeight,classSubsetIndicator,classAnchorSets,ha,walkEdgeIndicator]

/-- The observed word corresponding to the two tests of a cross matrix. -/
noncomputable def crossTestWordMass (G : RootedGraph n) (ξ : VertexColouring n m)
    (a b : Fin (m:ℕ)) :
    Option (SingletonColours ξ) → Option (SingletonColours ξ) → ℝ
  | none,none => stationaryListWordMass G ξ a [b]
  | some c,none => stationaryListWordMass G ξ c.val [a,b]
  | none,some d => stationaryListWordMass G ξ a [b,d.val]
  | some c,some d => stationaryListWordMass G ξ c.val [a,b,d.val]

/-- All four observed weighted pairing identities in Step 4. -/
theorem classAdjacency_test_pairing (G : RootedGraph n) (ξ : VertexColouring n m)
    (a b : Fin (m:ℕ)) (i j : Option (SingletonColours ξ)) :
    classTest (classDegreeWeight G ξ a) (classAnchorSets G ξ a) i ⬝ᵥ
      (classAdjacencyMatrix G ξ a b *ᵥ
        classTest (classDegreeWeight G ξ b) (classAnchorSets G ξ b) j) =
      totalDegree G*crossTestWordMass G ξ a b i j := by
  unfold dotProduct
  simp only [Matrix.mulVec_apply_eq_sum,classAdjacencyMatrix,Matrix.of_apply]
  cases i with
  | none =>
    cases j with
    | none =>
      rw [crossTestWordMass,scaledStationaryListWordMass_two]
      simp only [classTest,one_mul,mul_one]
      unfold orderedColourEdges
      rw [Nat.cast_sum]
      simp_rw [neighbourColourCount_eq_sum_class,Finset.sum_coe_sort]
      exact Finset.sum_coe_sort (colourClass ξ a)
        (fun x => ∑ i ∈ colourClass ξ b, walkEdgeIndicator G x i)
    | some d =>
      rw [crossTestWordMass,scaledStationaryListWordMass_cons]
      simp_rw [classTest_some_eq_proportion,colourWordProbability_one_step]
      simp only [classTest,one_mul]
      rw [Finset.sum_comm]
      have hsum (v : Fin n) :
          (neighbourColourCount G ξ v a:ℝ)*(if ξ v=b then neighbourColourProportion G ξ v d.val else 0) =
          if ξ v=b then (neighbourColourCount G ξ v a:ℝ)*
            neighbourColourProportion G ξ v d.val else 0 := by
        split_ifs <;> simp
      simp_rw [hsum]
      rw [← Finset.sum_filter]
      change (∑ v : ColourVertices ξ b, ∑ u : ColourVertices ξ a,
          walkEdgeIndicator G u.val v.val*neighbourColourProportion G ξ v.val d.val)=_
      apply (Finset.sum_coe_sort (colourClass ξ b)
        (fun v => ∑ u : ColourVertices ξ a,
          walkEdgeIndicator G u.val v*neighbourColourProportion G ξ v d.val)).trans
      rw [colourClass,Finset.sum_filter,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : ξ v=b
      · simp only [hv,if_true]
        rw [← Finset.sum_mul,neighbourColourCount_eq_sum_class]
        congr 1
        apply Finset.sum_congr rfl
        intro u _
        rw [walkEdgeIndicator_symm G u v]
      · simp [hv]
  | some c =>
    cases j with
    | none =>
      rw [crossTestWordMass,scaledStationaryListWordMass_three]
      simp_rw [classTest_some_eq_proportion]
      simp only [classTest,one_mul,mul_one]
      apply (Finset.sum_coe_sort (colourClass ξ a)
        (fun u => neighbourColourProportion G ξ u c.val *
          ∑ v : ColourVertices ξ b, walkEdgeIndicator G u v.val)).trans
      apply Finset.sum_congr rfl
      intro u _
      rw [← neighbourColourCount_eq_sum_class]
      unfold neighbourColourProportion
      field_simp [ne_of_gt (walkDegree_pos G u)] <;> ring
    | some d =>
      rw [crossTestWordMass,scaledStationaryListWordMass_four]
      simp_rw [classTest_some_eq_proportion,Finset.mul_sum]
      apply (Finset.sum_coe_sort (colourClass ξ a)
        (fun u => ∑ v : ColourVertices ξ b,
          neighbourColourProportion G ξ u c.val *
            (walkEdgeIndicator G u v.val*neighbourColourProportion G ξ v.val d.val))).trans
      apply Finset.sum_congr rfl
      intro u _
      apply (Finset.sum_coe_sort (colourClass ξ b)
        (fun v => neighbourColourProportion G ξ u c.val *
          (walkEdgeIndicator G u v*neighbourColourProportion G ξ v d.val))).trans
      apply Finset.sum_congr rfl
      intro v _
      ring

/-- A cross pairing is unchanged by bijective changes of the row and
column types. -/
theorem crossPairing_congr_equiv
    {U W U' W' : Type*} [Fintype U] [Fintype W] [Fintype U'] [Fintype W']
    (e : U ≃ U') (f : W ≃ W') (A : Matrix U' W' ℝ)
    (x : U' → ℝ) (y : W' → ℝ) :
    (x ∘ e) ⬝ᵥ (Matrix.of (fun u v => A (e u) (f v)) *ᵥ (y ∘ f)) =
      x ⬝ᵥ (A *ᵥ y) := by
  unfold dotProduct
  simp only [Matrix.mulVec_apply_eq_sum,Matrix.of_apply,Function.comp_apply]
  apply Fintype.sum_equiv e
  intro u
  congr 1
  exact Fintype.sum_equiv f _ _ (fun _ => rfl)

/-- A column of outside adjacencies lies in the recovery space after
any matching of the vertices and singleton-neighbour subsets. The
index map need only be surjective. -/
theorem outsideColumn_mem_recoverySpace
    {U I : Type*} [Fintype U] [DecidableEq U]
    (G : RootedGraph n) (ξ : VertexColouring n m)
    (hG : ¬badReconstructionColouring G.graph.val ξ)
    (a : Fin (m:ℕ)) (e : U ≃ ColourVertices ξ a)
    (f : I → SingletonColours ξ) (hf : Function.Surjective f)
    (S : I → Finset U)
    (hS : ∀ i u, u∈S i ↔ e u∈classAnchorSets G ξ a (f i))
    (z : Fin n) (hz : ξ z≠a) :
    (fun u => walkEdgeIndicator G (e u).val z)∈
      classRecoverySpace (classDegreeWeight G ξ a ∘ e) S := by
  classical
  by_cases h3 : Fintype.card U=3
  · apply triple_column_mem_classRecoverySpace _ S h3
    by_cases hne : ∃ u : U, G.graph.val.Adj (e u).val z
    · right
      obtain ⟨u,hu⟩ := hne
      have hc : (colourClass ξ a).card=3 := by
        rw [← Fintype.card_coe,← Fintype.card_congr e]
        exact h3
      have hmem : (e u).val∈neighboursIn G.graph.val (colourClass ξ a) z :=
        (mem_neighboursIn _ _ _ _).mpr ⟨(e u).property,hu.symm⟩
      obtain ⟨_,hwit⟩ := goodTriple_outside_and_witness G ξ hG a hc
      obtain ⟨y,_,hy,he⟩ := hwit z (fun h => hz (mem_colourClass.mp h)) ⟨_,hmem⟩
      have hb : (colourClass ξ (ξ y)).card=1 := by
        rw [colourClass_eq_singleton_of_singletonColourAt hy]
        simp
      obtain ⟨i,hi⟩ := hf ⟨ξ y,hb⟩
      refine ⟨i,?_⟩
      funext v
      have hp : v∈S i ↔ G.graph.val.Adj (e v).val z := by
        rw [hS,hi]
        change e v∈singletonNeighbourSubset G ξ a (ξ y) hb ↔ _
        rw [mem_singletonNeighbourSubset,singletonVertex_eq ξ hy]
        have hmem' := congrArg (fun T : Finset (Fin n) => (e v).val∈T) he
        have ha := Iff.of_eq hmem'
        simp only [mem_neighboursIn,(e v).property,true_and] at ha
        exact (G.graph.val.adj_comm _ _).trans (ha.trans (G.graph.val.adj_comm _ _))
      by_cases h : G.graph.val.Adj (e v).val z
      · simp [walkEdgeIndicator,classSubsetIndicator,h,hp.mpr h]
      · have hmem : v∉S i := fun hv => h (hp.mp hv)
        simp [walkEdgeIndicator,classSubsetIndicator,h,hmem]
    · left
      funext u
      have h : ¬G.graph.val.Adj (e u).val z := fun hu => hne ⟨u,hu⟩
      simp [walkEdgeIndicator,h]
  · apply small_column_mem_classRecoverySpace _ S h3
    intro u v hw hsame
    by_cases huv : u=v
    · subst v
      rfl
    have hne : (e u).val≠(e v).val := fun h => huv (e.injective (Subtype.ext h))
    have hcol : ξ (e u).val=ξ (e v).val :=
      (mem_colourClass.mp (e u).property).trans (mem_colourClass.mp (e v).property).symm
    have hdeg : walkDegree G (e u).val=walkDegree G (e v).val := inv_injective hw
    have hs : ∀ y, singletonColourAt ξ y →
        (G.graph.val.Adj (e u).val y ↔ G.graph.val.Adj (e v).val y) := by
      intro y hy
      have hb : (colourClass ξ (ξ y)).card=1 := by
        rw [colourClass_eq_singleton_of_singletonColourAt hy]
        simp
      obtain ⟨i,hi⟩ := hf ⟨ξ y,hb⟩
      have hh := hsame i
      rw [hS,hS,hi] at hh
      change (e u∈singletonNeighbourSubset G ξ a (ξ y) hb ↔
        e v∈singletonNeighbourSubset G ξ a (ξ y) hb) at hh
      simpa only [mem_singletonNeighbourSubset,singletonVertex_eq ξ hy] using hh
    have hzu : z≠(e u).val := fun h => hz ((congrArg ξ h).trans (mem_colourClass.mp (e u).property))
    have hzv : z≠(e v).val := fun h => hz ((congrArg ξ h).trans (mem_colourClass.mp (e v).property))
    have hh := goodPair_outsideAdj_iff G ξ hG hne hcol hdeg hs z hzu hzv
    unfold walkEdgeIndicator
    rw [hh]

/-- Step 4: all the cross matrices agree after the matched
class equivalences. -/
theorem matchedColourClass_crossAdjacency (G H : RootedGraph n)
    (ξ η : VertexColouring n m)
    (hG : ¬badReconstructionColouring G.graph.val ξ)
    (hH : ¬badReconstructionColouring H.graph.val η)
    (h : ∀ (k : Fin 4) (a : InitialPath (Fin (m:ℕ)) k.val),
      stationaryColourWordMass G ξ a=stationaryColourWordMass H η a)
    (a b : Fin (m:ℕ)) (hab : a≠b)
    (ea : MatchedColourClass G H ξ η a) (eb : MatchedColourClass G H ξ η b) :
    ∀ (u : ColourVertices ξ a) (v : ColourVertices ξ b),
      G.graph.val.Adj u.val v.val ↔ H.graph.val.Adj (ea.equiv u).val (eb.equiv v).val := by
  classical
  obtain ⟨h1,h2,h3,h4⟩ := listWordMass_eq_of_shortWordMass_eq G H ξ η h
  have hD := totalDegree_eq_of_equal_pairMass G H ξ η hG hH h2
  have hsing := singletonColourClass_iff_of_equal_shortWordMass G H ξ η hG hH h
  let f : SingletonColours ξ → SingletonColours η := fun i => ⟨i.val,(hsing i.val).mp i.property⟩
  have hf : Function.Surjective f := fun i => ⟨⟨i.val,(hsing i.val).mpr i.property⟩,rfl⟩
  let U := ColourVertices ξ a
  let W := ColourVertices ξ b
  let Sa := classAnchorSets G ξ a
  let Sb := classAnchorSets G ξ b
  let wa := classDegreeWeight G ξ a
  let wb := classDegreeWeight G ξ b
  let za := classDegreeWeight H η a ∘ ea.equiv
  let zb := classDegreeWeight H η b ∘ eb.equiv
  let A := classAdjacencyMatrix G ξ a b
  let B : Matrix U W ℝ := Matrix.of (fun u v =>
    classAdjacencyMatrix H η a b (ea.equiv u) (eb.equiv v))
  let K := classRecoverySpace wa Sa
  let L := classRecoverySpace wb Sb
  have hUa : Fintype.card U≤3 := by
    simpa only [U,Fintype.card_coe] using goodColouring_class_card_le_three G ξ hG a
  have hWb : Fintype.card W≤3 := by
    simpa only [W,Fintype.card_coe] using goodColouring_class_card_le_three G ξ hG b
  have hsa : ∀ i u, u∈Sa i ↔ ea.equiv u∈classAnchorSets H η a (f i) :=
    fun i u => ea.anchors i.val i.property (f i).property u
  have hsb : ∀ i v, v∈Sb i ↔ eb.equiv v∈classAnchorSets H η b (f i) :=
    fun i v => eb.anchors i.val i.property (f i).property v
  have hwa : Fintype.card U≠3 → wa=za := by
    intro hn
    have hc : (colourClass ξ a).card≤2 := by
      have hh : Fintype.card U≤2 := by omega
      simpa only [U,Fintype.card_coe] using hh
    funext u
    exact congrArg Inv.inv (ea.smallDegrees hc u)
  have hwb : Fintype.card W≠3 → wb=zb := by
    intro hn
    have hc : (colourClass ξ b).card≤2 := by
      have hh : Fintype.card W≤2 := by omega
      simpa only [W,Fintype.card_coe] using hh
    funext v
    exact congrArg Inv.inv (eb.smallDegrees hc v)
  have hKa : classRecoverySpace za Sa=K := by
    by_cases hc : Fintype.card U=3
    · have hc' : Fintype.card (ColourVertices ξ a)=3 := by simpa only [U] using hc
      simp only [classRecoverySpace,K,hc',if_true]
    · rw [← hwa hc]
  have hLb : classRecoverySpace zb Sb=L := by
    by_cases hc : Fintype.card W=3
    · have hc' : Fintype.card (ColourVertices ξ b)=3 := by simpa only [W] using hc
      simp only [classRecoverySpace,L,hc',if_true]
    · rw [← hwb hc]
  have hga (i j : SingletonColours ξ) :
      weightedIntersection wa (Sa i) (Sa j)=weightedIntersection za (Sa i) (Sa j) := by
    calc
      _ = totalDegree G*stationaryListWordMass G ξ i.val [a,j.val] :=
        singletonNeighbourSubset_weightedIntersection G ξ a i.val j.val i.property j.property
      _ = totalDegree H*stationaryListWordMass H η i.val [a,j.val] := by rw [hD,h3]
      _ = _ := by
        rw [← singletonNeighbourSubset_weightedIntersection H η a i.val j.val
          (f i).property (f j).property]
        exact (weightedIntersection_congr_equiv ea.equiv _ _ _ _ _ (hsa i) (hsa j)).symm
  have hgb (i j : SingletonColours ξ) :
      weightedIntersection wb (Sb i) (Sb j)=weightedIntersection zb (Sb i) (Sb j) := by
    calc
      _ = totalDegree G*stationaryListWordMass G ξ i.val [b,j.val] :=
        singletonNeighbourSubset_weightedIntersection G ξ b i.val j.val i.property j.property
      _ = totalDegree H*stationaryListWordMass H η i.val [b,j.val] := by rw [hD,h3]
      _ = _ := by
        rw [← singletonNeighbourSubset_weightedIntersection H η b i.val j.val
          (f i).property (f j).property]
        exact (weightedIntersection_congr_equiv eb.equiv _ _ _ _ _ (hsb i) (hsb j)).symm
  have hAc (v : W) : A.col v∈K := by
    exact outsideColumn_mem_recoverySpace G ξ hG a (Equiv.refl U) id
      Function.surjective_id Sa (fun _ _ => Iff.rfl) v.val
      (fun he => hab (he.symm.trans (mem_colourClass.mp v.property)))
  have hAr (u : U) : A.row u∈L := by
    have hh := outsideColumn_mem_recoverySpace G ξ hG b (Equiv.refl W) id
      Function.surjective_id Sb (fun _ _ => Iff.rfl) u.val
      (fun he => hab ((mem_colourClass.mp u.property).symm.trans he))
    have hh' : (fun v : W => walkEdgeIndicator G v.val u.val)∈L := by
      simpa only [L,wb,Function.comp_def,Equiv.refl_apply] using hh
    change (fun v : W => walkEdgeIndicator G u.val v.val)∈L
    convert hh' using 1
    funext v
    exact walkEdgeIndicator_symm G u.val v.val
  have hBc (v : W) : B.col v∈K := by
    rw [← hKa]
    exact outsideColumn_mem_recoverySpace H η hH a ea.equiv f hf Sa hsa (eb.equiv v).val
      (fun he => hab (he.symm.trans (mem_colourClass.mp (eb.equiv v).property)))
  have hBr (u : U) : B.row u∈L := by
    rw [← hLb]
    have hh := outsideColumn_mem_recoverySpace H η hH b eb.equiv f hf Sb hsb (ea.equiv u).val
      (fun he => hab ((mem_colourClass.mp (ea.equiv u).property).symm.trans he))
    change (fun v : W => walkEdgeIndicator H (ea.equiv u).val (eb.equiv v).val)∈_
    convert hh using 1
    funext v
    exact walkEdgeIndicator_symm H (ea.equiv u).val (eb.equiv v).val
  have hta (i : Option (SingletonColours ξ)) :
      classTest za Sa i=classTest (classDegreeWeight H η a) (classAnchorSets H η a)
        (i.map f) ∘ ea.equiv := by
    funext u
    cases i with
    | none => rfl
    | some i =>
      simp only [classTest,Function.comp_apply,Option.map_some,za,classSubsetIndicator,hsa]
  have htb (i : Option (SingletonColours ξ)) :
      classTest zb Sb i=classTest (classDegreeWeight H η b) (classAnchorSets H η b)
        (i.map f) ∘ eb.equiv := by
    funext v
    cases i with
    | none => rfl
    | some i =>
      simp only [classTest,Function.comp_apply,Option.map_some,zb,classSubsetIndicator,hsb]
  have hp (i j : Option (SingletonColours ξ)) :
      classTest wa Sa i ⬝ᵥ (A *ᵥ classTest wb Sb j)=
      classTest za Sa i ⬝ᵥ (B *ᵥ classTest zb Sb j) := by
    rw [hta,htb,crossPairing_congr_equiv]
    rw [classAdjacency_test_pairing,classAdjacency_test_pairing,hD]
    cases i <;> cases j <;> simp [crossTestWordMass,f,h2,h3,h4]
  have heq : A=B := crossMatrix_eq_of_separating_tests A B K L
    (classTest wa Sa) (classTest za Sa) (classTest wb Sb) (classTest zb Sb)
    hAc hBc hAr hBr
    (classTest_transfer wa za Sa hwa hga)
    (classTest_transfer wb zb Sb hwb hgb)
    (classTest_separates wa Sa (classDegreeWeight_pos G ξ a) hUa
      (classAnchorSets_nonempty_pair G ξ hG a))
    (classTest_separates wb Sb (classDegreeWeight_pos G ξ b) hWb
      (classAnchorSets_nonempty_pair G ξ hG b)) hp
  intro u v
  have he := congrArg (fun M : Matrix U W ℝ => M u v) heq
  change walkEdgeIndicator G u.val v.val =
    walkEdgeIndicator H (ea.equiv u).val (eb.equiv v).val at he
  by_cases hGadj : G.graph.val.Adj u.val v.val <;>
    by_cases hHadj : H.graph.val.Adj (ea.equiv u).val (eb.equiv v).val <;>
    simp_all [walkEdgeIndicator]

end GraphReconstruction
