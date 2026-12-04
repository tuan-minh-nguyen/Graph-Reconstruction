module

public import GraphReconstruction.SmallClassRecovery
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Recovery of the internal edges of a colour class

The weighted singleton-neighbour intersections determine the total
reciprocal-degree weight of each class of vertices with identical
singleton neighbours. In particular the degree of a vertex which is
alone in such a class is determined. For at most three vertices, the
internal edge count and the internal degrees of these individual
vertices determine the internal graph up to a permutation preserving
the singleton-neighbour sets.
-/

@[expose] public section

open Finset Function
open scoped BigOperators

namespace GraphReconstruction

section ProfileWeights

variable {U I : Type*} [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]

/-- The set of singleton colours adjacent to a vertex in a class. -/
def singletonNeighbourColours (S : I → Finset U) (u : U) : Finset I :=
  Finset.univ.filter (fun i => u∈S i)

@[simp] theorem mem_singletonNeighbourColours (S : I → Finset U) (u : U) (i : I) :
    i∈singletonNeighbourColours S u ↔ u∈S i := by
  simp [singletonNeighbourColours]

theorem singletonNeighbourColours_eq_iff (S : I → Finset U) (u v : U) :
    singletonNeighbourColours S u=singletonNeighbourColours S v ↔
      ∀ i, u∈S i ↔ v∈S i := by
  constructor
  · intro h i
    rw [← mem_singletonNeighbourColours S u,← mem_singletonNeighbourColours S v,h]
  · intro h
    ext i
    simpa only [mem_singletonNeighbourColours] using h i

private def distinctNeighbourColourSets (S : I → Finset U) : Finset (Finset I) :=
  Finset.univ.image (singletonNeighbourColours S)

def neighbourColourSetWeight (S : I → Finset U) (w : U → ℝ)
    (p : Finset I) : ℝ :=
  ∑ u : U, if singletonNeighbourColours S u=p then w u else 0

private theorem sum_neighbourColourSetWeight (S : I → Finset U) (w : U → ℝ)
    (i j : I) :
    (∑ p : ↥(distinctNeighbourColourSets S),
      if i∈p.val ∧ j∈p.val then neighbourColourSetWeight S w p.val else 0)=
      weightedIntersection w (S i) (S j) := by
  classical
  unfold neighbourColourSetWeight weightedIntersection
  have h : (∑ p : ↥(distinctNeighbourColourSets S),
      if i∈p.val ∧ j∈p.val then
        ∑ u : U, if singletonNeighbourColours S u=p.val then w u else 0 else 0)=
      ∑ p : ↥(distinctNeighbourColourSets S), ∑ u : U,
        if singletonNeighbourColours S u=p.val ∧ i∈p.val ∧ j∈p.val then w u else 0 := by
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : i∈p.val ∧ j∈p.val
    · simp [hp]
    · simp [hp]
  rw [h,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  let p₀ : ↥(distinctNeighbourColourSets S) :=
    ⟨singletonNeighbourColours S u,Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩⟩
  rw [Finset.sum_eq_single p₀]
  · simp [p₀]
  · intro p _ hp
    have hne : singletonNeighbourColours S u≠p.val := fun he => hp (Subtype.ext he.symm)
    simp [hne]
  · simp

/-- Equality of the pairwise weighted intersections determines the
sum of the weights in each set of vertices with the same singleton
neighbours. All the singleton-neighbour sets of vertices must be nonempty. -/
theorem neighbourColourSetWeights_eq (S : I → Finset U) (w z : U → ℝ)
    (hU : Fintype.card U≤3) (hcover : ∀ u, ∃ i, u∈S i)
    (hgram : ∀ i j, weightedIntersection w (S i) (S j)=weightedIntersection z (S i) (S j)) :
    ∀ u, neighbourColourSetWeight S w (singletonNeighbourColours S u)=
      neighbourColourSetWeight S z (singletonNeighbourColours S u) := by
  classical
  let P := ↥(distinctNeighbourColourSets S)
  let B : P → Finset I := Subtype.val
  let W : P → ℝ := fun p => neighbourColourSetWeight S w p.val
  let Z : P → ℝ := fun p => neighbourColourSetWeight S z p.val
  have hP : Fintype.card P≤3 := by
    rw [Fintype.card_coe]
    exact (Finset.card_image_le.trans (by simpa only [Finset.card_univ] using hU))
  have hB (p : P) : (B p).Nonempty := by
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp p.property
    obtain ⟨i,hi⟩ := hcover u
    change p.val.Nonempty
    rw [← hu]
    exact ⟨i,(mem_singletonNeighbourColours S u i).mpr hi⟩
  have he : W=Z := groupWeights_unique_of_card_le_three B hP hB Subtype.val_injective W Z
    (fun i j => by
      dsimp [B,W,Z]
      rw [sum_neighbourColourSetWeight,sum_neighbourColourSetWeight,hgram])
  intro u
  let p : P := ⟨singletonNeighbourColours S u,Finset.mem_image.mpr
    ⟨u,Finset.mem_univ _,rfl⟩⟩
  exact congrFun he p

/-- When a vertex is the only vertex with its singleton-neighbour set,
its individual weight is determined. -/
theorem uniqueNeighbourColourSet_weight_eq (S : I → Finset U) (w z : U → ℝ)
    (hU : Fintype.card U≤3) (hcover : ∀ u, ∃ i, u∈S i)
    (hgram : ∀ i j, weightedIntersection w (S i) (S j)=weightedIntersection z (S i) (S j))
    (u : U) (hu : ∀ v, singletonNeighbourColours S v=singletonNeighbourColours S u → v=u) :
    w u=z u := by
  classical
  have h := neighbourColourSetWeights_eq S w z hU hcover hgram u
  have hsingle (f : U → ℝ) : neighbourColourSetWeight S f (singletonNeighbourColours S u)=f u := by
    unfold neighbourColourSetWeight
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hv
      split_ifs with he
      · exact (hv (hu v he)).elim
      · rfl
    · simp
  rw [hsingle,hsingle] at h
  exact h

end ProfileWeights

section FiniteInternalGraphs

/-- The degree of a vertex in a finite Boolean adjacency array. -/
def boolAdjDegree {U : Type*} [Fintype U] (A : U → U → Bool) (u : U) : ℕ :=
  ∑ v : U, if A u v then 1 else 0

/-- The number of ordered adjacent pairs in the array. -/
def boolAdjTotal {U : Type*} [Fintype U] (A : U → U → Bool) : ℕ :=
  ∑ u : U, boolAdjDegree A u

/-- An array on three vertices is described by its three opposite edges. -/
private def triangleAdj (x : Fin 3 → Bool) (i j : Fin 3) : Bool :=
  if i=j then false else
    x (if i≠0 ∧ j≠0 then 0 else if i≠1 ∧ j≠1 then 1 else 2)

private def triangleEdges (A : Fin 3 → Fin 3 → Bool) (i : Fin 3) : Bool :=
  if i=0 then A 1 2 else if i=1 then A 0 2 else A 0 1

private theorem triangleAdj_edges (A : Fin 3 → Fin 3 → Bool)
    (hs : ∀ i j, A i j=A j i) (hd : ∀ i, A i i=false) :
    ∀ i j, triangleAdj (triangleEdges A) i j=A i j := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [triangleAdj,triangleEdges,hd,hs 1 0,hs 2 0,hs 2 1]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- The finite check of all pairs of simple graphs on three vertices and
all partitions represented by maps to Fin 3. We use kernel-checked
decidable reflection; no native computation or extra axiom is required. -/
private theorem triangle_internal_matching :
    ∀ (x y : Fin 3 → Bool) (p : Fin 3 → Fin 3),
      boolAdjTotal (triangleAdj x)=boolAdjTotal (triangleAdj y) →
      (∀ i, (∀ j, p j=p i → j=i) →
        boolAdjDegree (triangleAdj x) i=boolAdjDegree (triangleAdj y) i) →
      ∃ e : Fin 3 → Fin 3, (∀ i j, e i=e j → i=j) ∧
        (∀ i, p (e i)=p i) ∧
        (∀ i j, triangleAdj x i j=triangleAdj y (e i) (e j)) := by
  decide

/-- Transfer the finite three-vertex matching result to an arbitrary
three-element finite type and arbitrary prescribed vertex classes. -/
theorem three_vertex_internal_matching
    {U P : Type*} [Fintype U] [DecidableEq U] [DecidableEq P]
    (hU : Fintype.card U=3) (A B : U → U → Bool) (p : U → P)
    (hAs : ∀ i j, A i j=A j i) (hBs : ∀ i j, B i j=B j i)
    (hAd : ∀ i, A i i=false) (hBd : ∀ i, B i i=false)
    (htotal : boolAdjTotal A=boolAdjTotal B)
    (hdeg : ∀ i, (∀ j, p j=p i → j=i) → boolAdjDegree A i=boolAdjDegree B i) :
    ∃ e : Equiv.Perm U, (∀ i, p (e i)=p i) ∧ ∀ i j, A i j=B (e i) (e j) := by
  classical
  let f : U ≃ Fin 3 := Fintype.equivFinOfCardEq hU
  let Q := (Finset.univ : Finset U).image p
  have hQ : Q.card≤3 := Finset.card_image_le.trans (by simpa [hU])
  let code : Q ↪ Fin 3 := Q.equivFin.toEmbedding.trans
    ⟨fun i => ⟨i.val,i.isLt.trans_le hQ⟩,
      fun _ _ h => Fin.ext (congrArg (fun k : Fin 3 => k.val) h)⟩
  let q (i : Fin 3) : Fin 3 := code ⟨p (f.symm i),
    Finset.mem_image.mpr ⟨f.symm i,Finset.mem_univ _,rfl⟩⟩
  have hq (i j : Fin 3) : q i=q j ↔ p (f.symm i)=p (f.symm j) := by
    constructor
    · intro h
      exact congrArg Subtype.val (code.injective h)
    · intro h
      exact congrArg code (Subtype.ext h)
  let A' : Fin 3 → Fin 3 → Bool := fun i j => A (f.symm i) (f.symm j)
  let B' : Fin 3 → Fin 3 → Bool := fun i j => B (f.symm i) (f.symm j)
  have hA' : triangleAdj (triangleEdges A')=A' := by
    funext i j
    exact triangleAdj_edges A' (fun i j => hAs _ _) (fun i => hAd _) i j
  have hB' : triangleAdj (triangleEdges B')=B' := by
    funext i j
    exact triangleAdj_edges B' (fun i j => hBs _ _) (fun i => hBd _) i j
  have hdegree (C : U → U → Bool) (i : Fin 3) :
      boolAdjDegree (fun x y => C (f.symm x) (f.symm y)) i=boolAdjDegree C (f.symm i) := by
    unfold boolAdjDegree
    exact Fintype.sum_equiv f.symm _ _ (fun _ => rfl)
  have htot (C : U → U → Bool) :
      boolAdjTotal (fun x y => C (f.symm x) (f.symm y))=boolAdjTotal C := by
    unfold boolAdjTotal
    simp_rw [hdegree C]
    exact Fintype.sum_equiv f.symm _ _ (fun _ => rfl)
  have hh : boolAdjTotal (triangleAdj (triangleEdges A'))=
      boolAdjTotal (triangleAdj (triangleEdges B')) := by
    rw [hA',hB',htot A,htot B]
    exact htotal
  have hhdeg (i : Fin 3) (hi : ∀ j, q j=q i → j=i) :
      boolAdjDegree (triangleAdj (triangleEdges A')) i=
        boolAdjDegree (triangleAdj (triangleEdges B')) i := by
    rw [hA',hB',hdegree A,hdegree B]
    apply hdeg
    intro u hu
    have he : f u=i := hi (f u) ((hq (f u) i).mpr (by simpa using hu))
    exact (f.symm_apply_apply u).symm.trans (congrArg f.symm he)
  obtain ⟨g,hgi,hgp,hg⟩ := triangle_internal_matching
    (triangleEdges A') (triangleEdges B') q hh hhdeg
  let g' : Equiv.Perm (Fin 3) := Equiv.ofBijective g
    ⟨fun _ _ h => hgi _ _ h,Finite.surjective_of_injective (fun _ _ h => hgi _ _ h)⟩
  let e : Equiv.Perm U := (f.trans g').trans f.symm
  refine ⟨e,?_,?_⟩
  · intro i
    change p (f.symm (g (f i)))=p i
    simpa only [Equiv.symm_apply_apply] using (hq (g (f i)) (f i)).mp (hgp (f i))
  · intro i j
    change A i j=B (f.symm (g (f i))) (f.symm (g (f j)))
    have h := hg (f i) (f j)
    rw [hA',hB'] at h
    simpa only [A',B',Equiv.symm_apply_apply] using h

/-- For fewer than three vertices, the total number of ordered adjacent
pairs already determines the adjacency array on the given vertex set. -/
theorem small_internal_adjacency_eq
    {U : Type*} [Fintype U] [DecidableEq U] (hU : Fintype.card U≤2)
    (A B : U → U → Bool)
    (hAs : ∀ i j, A i j=A j i) (hBs : ∀ i j, B i j=B j i)
    (hAd : ∀ i, A i i=false) (hBd : ∀ i, B i i=false)
    (htotal : boolAdjTotal A=boolAdjTotal B) : A=B := by
  classical
  by_cases htwo : Fintype.card U=2
  · obtain ⟨u,v,huv,he⟩ := Finset.card_eq_two.mp
      (show (Finset.univ : Finset U).card=2 by simpa using htwo)
    have hall (z : U) : z=u ∨ z=v := by
      have h : z∈(Finset.univ : Finset U) := Finset.mem_univ _
      simpa [he] using h
    have h : (if A u v then (1:ℕ) else 0)+(if A u v then 1 else 0)=
        (if B u v then (1:ℕ) else 0)+(if B u v then 1 else 0) := by
      simpa only [boolAdjTotal,boolAdjDegree,he,Finset.sum_pair huv,
        hAd,hBd,hAs v u,hBs v u,Bool.false_eq_true,if_false,zero_add,add_zero] using htotal
    have hab : A u v=B u v := by
      cases ha : A u v <;> cases hb : B u v <;> simp_all
    funext i j
    rcases hall i with hi|hi <;> rcases hall j with hj|hj <;> rw [hi,hj]
    · rw [hAd,hBd]
    · exact hab
    · rw [hAs v u,hBs v u,hab]
    · rw [hAd,hBd]
  · have hone : Fintype.card U≤1 := by omega
    funext i j
    have h : i=j := Fintype.card_le_one_iff.mp hone i j
    subst j
    rw [hAd,hBd]

end FiniteInternalGraphs

end GraphReconstruction
