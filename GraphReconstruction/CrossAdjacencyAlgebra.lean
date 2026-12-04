module

public import GraphReconstruction.PairDegreeAlgebra
public import GraphReconstruction.ReconstructionAlgebra
import Mathlib.Tactic

/-!
# Direct recovery of the matrices of outside adjacencies

We work on the vertices of a colour class instead of introducing its
partition as a second finite type. In a triple class every nonzero outside
adjacency column is a singleton-neighbour indicator. Consequently equality
of the weighted Gram entries allows us to change the degree weights in a
test against any outside adjacency column. For classes of size at most two
we first match the degrees. The unweighted constant vector, together with
the weighted singleton-neighbour indicators, then separates the allowable
columns. The matrix comparison below combines these facts on both sides.
-/

@[expose] public section

open Finset Function
open scoped BigOperators Matrix

namespace GraphReconstruction

section MatrixComparison

variable {U W I J : Type*} [Fintype U] [Fintype W]

private theorem cross_mulVec_mem {K : Submodule ℝ (U → ℝ)} (B : Matrix U W ℝ)
    (h : ∀ j, B.col j ∈ K) (y : W → ℝ) : B *ᵥ y ∈ K := by
  classical
  have hr : LinearMap.range B.mulVecLin ≤ K := by
    rw [Matrix.range_mulVecLin,Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    exact h j
  exact hr ⟨y,rfl⟩

/-- Equality of the test pairings determines the cross adjacency matrix,
even when the two families of weighted test vectors initially differ.
The tests must agree as linear functionals on the column and row spaces. -/
theorem crossMatrix_eq_of_separating_tests
    (A B : Matrix U W ℝ) (K : Submodule ℝ (U → ℝ)) (L : Submodule ℝ (W → ℝ))
    (x x' : I → U → ℝ) (y y' : J → W → ℝ)
    (hAc : ∀ j, A.col j∈K) (hBc : ∀ j, B.col j∈K)
    (hAr : ∀ i, A.row i∈L) (hBr : ∀ i, B.row i∈L)
    (htransferX : ∀ i z, z∈K → x i ⬝ᵥ z=x' i ⬝ᵥ z)
    (htransferY : ∀ j z, z∈L → y j ⬝ᵥ z=y' j ⬝ᵥ z)
    (hsepX : ∀ z, z∈K → (∀ i, x i ⬝ᵥ z=0) → z=0)
    (hsepY : ∀ z, z∈L → (∀ j, y j ⬝ᵥ z=0) → z=0)
    (hpair : ∀ i j, x i ⬝ᵥ (A *ᵥ y j)=x' i ⬝ᵥ (B *ᵥ y' j)) :
    A=B := by
  classical
  have hBpair (i : I) (j : J) : x i ⬝ᵥ (B *ᵥ y j)=x' i ⬝ᵥ (B *ᵥ y' j) := by
    calc
      _ = y j ⬝ᵥ (Bᵀ *ᵥ x i) := (Matrix.dotProduct_transpose_mulVec B (y j) (x i)).symm
      _ = y' j ⬝ᵥ (Bᵀ *ᵥ x i) :=
        htransferY j _ (cross_mulVec_mem Bᵀ
          (by simpa only [Matrix.col_transpose] using hBr) _)
      _ = x i ⬝ᵥ (B *ᵥ y' j) := Matrix.dotProduct_transpose_mulVec B (y' j) (x i)
      _ = _ := htransferX i _ (cross_mulVec_mem B hBc _)
  let D := A-B
  have hDc (j : W) : D.col j∈K := K.sub_mem (hAc j) (hBc j)
  have hDr (i : U) : D.row i∈L := L.sub_mem (hAr i) (hBr i)
  have hD (j : J) : D *ᵥ y j=0 := by
    apply hsepX _ (cross_mulVec_mem D hDc _)
    intro i
    change x i ⬝ᵥ ((A-B)*ᵥ y j)=0
    rw [Matrix.sub_mulVec,dotProduct_sub,sub_eq_zero]
    exact (hpair i j).trans (hBpair i j).symm
  have hrow (i : U) : D.row i=0 := by
    apply hsepY _ (hDr i)
    intro j
    have hh := congrFun (hD j) i
    rw [dotProduct_comm]
    exact hh
  apply sub_eq_zero.mp
  ext i j
  exact congrFun (hrow i) j

end MatrixComparison

section ClassTests

variable {U I : Type*} [Fintype U] [DecidableEq U]

/-- Indicator of a subset of one colour class. -/
def classSubsetIndicator (S : Finset U) : U → ℝ := fun u => if u∈S then 1 else 0

/-- The first test counts vertices; the remaining tests use reciprocal
degrees on the singleton-neighbour subsets. -/
noncomputable def classTest (w : U → ℝ) (S : I → Finset U) : Option I → U → ℝ
  | none => fun _ => 1
  | some i => fun u => w u*classSubsetIndicator (S i) u

/-- The linear subspace of vectors constant on pairs of vertices whose
degree weights and singleton-neighbour membership agree. -/
def pairRecoverySpace (w : U → ℝ) (S : I → Finset U) : Submodule ℝ (U → ℝ) where
  carrier := {x | ∀ u v, w u=w v → (∀ i, u∈S i ↔ v∈S i) → x u=x v}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy u v hw hs
    change x u+y u=x v+y v
    rw [hx u v hw hs,hy u v hw hs]
  smul_mem' := by
    intro r x hx u v hw hs
    change r*x u=r*x v
    rw [hx u v hw hs]

/-- For a triple we use the span of the singleton-neighbour indicators;
for smaller classes we use the preceding equality constraints. -/
noncomputable def classRecoverySpace (w : U → ℝ) (S : I → Finset U) :
    Submodule ℝ (U → ℝ) :=
  if Fintype.card U=3 then Submodule.span ℝ (Set.range (fun i => classSubsetIndicator (S i)))
  else pairRecoverySpace w S

theorem classTest_dot_indicator (w : U → ℝ) (S : I → Finset U) (i j : I) :
    classTest w S (some i) ⬝ᵥ classSubsetIndicator (S j)=weightedIntersection w (S i) (S j) := by
  unfold dotProduct weightedIntersection
  apply Finset.sum_congr rfl
  intro u _
  by_cases hi : u∈S i <;> by_cases hj : u∈S j <;>
    simp [classTest,classSubsetIndicator,hi,hj]

private theorem classSpan_test_transfer (w z : U → ℝ) (S : I → Finset U)
    (hgram : ∀ i j, weightedIntersection w (S i) (S j)=weightedIntersection z (S i) (S j))
    (i : Option I) (x : U → ℝ)
    (hx : x∈Submodule.span ℝ (Set.range (fun j => classSubsetIndicator (S j)))) :
    classTest w S i ⬝ᵥ x=classTest z S i ⬝ᵥ x := by
  cases i with
  | none => rfl
  | some i =>
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      rw [classTest_dot_indicator,classTest_dot_indicator,hgram]
    | zero => simp
    | add x y hx hy ihx ihy => rw [dotProduct_add,dotProduct_add,ihx,ihy]
    | smul r x hx ih => rw [dotProduct_smul,dotProduct_smul,ih]

/-- The test weights can be changed on the relevant subspace, using the
Gram entries when the class has three elements, and using the equality
of the matched degree weights for smaller classes. -/
theorem classTest_transfer (w z : U → ℝ) (S : I → Finset U)
    (hsmall : Fintype.card U≠3 → w=z)
    (hgram : ∀ i j, weightedIntersection w (S i) (S j)=weightedIntersection z (S i) (S j))
    (i : Option I) (x : U → ℝ) (hx : x∈classRecoverySpace w S) :
    classTest w S i ⬝ᵥ x=classTest z S i ⬝ᵥ x := by
  by_cases h : Fintype.card U=3
  · apply classSpan_test_transfer w z S hgram i x
    simpa only [classRecoverySpace,h,if_true] using hx
  · rw [hsmall h]

private theorem classSpan_test_separates (w : U → ℝ) (S : I → Finset U)
    (hw : ∀ u, 0<w u) (x : U → ℝ)
    (hx : x∈Submodule.span ℝ (Set.range (fun j => classSubsetIndicator (S j))))
    (htest : ∀ i, classTest w S (some i) ⬝ᵥ x=0) :
    x=0 := by
  let wx : U → ℝ := fun u => w u*x u
  have hbase (i : I) : classSubsetIndicator (S i) ⬝ᵥ wx=0 := by
    have he : classSubsetIndicator (S i) ⬝ᵥ wx=classTest w S (some i) ⬝ᵥ x := by
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro u _
      simp only [wx,classTest]
      ring
    rw [he,htest]
  have hall (z : U → ℝ) (hz : z∈Submodule.span ℝ (Set.range (fun i => classSubsetIndicator (S i)))) :
      z ⬝ᵥ wx=0 := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      exact hbase i
    | zero => simp
    | add a b ha hb iha ihb => rw [add_dotProduct,iha,ihb,add_zero]
    | smul r a ha ih => rw [smul_dotProduct,ih,smul_zero]
  have hzero := hall x hx
  have hs : (∑ u : U, w u*(x u)^2)=0 := by
    rw [← hzero]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro u _
    dsimp [wx]
    ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun u (_ : u∈(Finset.univ : Finset U)) => mul_nonneg (hw u).le (sq_nonneg _))).mp hs
  funext u
  have h := hz u (Finset.mem_univ u)
  have h' := (mul_eq_zero.mp h).resolve_left (ne_of_gt (hw u))
  exact eq_zero_of_mul_self_eq_zero (by simpa only [pow_two] using h')

private theorem pairSpace_test_separates (w : U → ℝ) (S : I → Finset U)
    (hw : ∀ u, 0<w u) (hU : Fintype.card U≤2)
    (hS : Fintype.card U=2 → ∃ i, (S i).Nonempty)
    (x : U → ℝ) (hx : x∈pairRecoverySpace w S)
    (htest : ∀ i : Option I, classTest w S i ⬝ᵥ x=0) :
    x=0 := by
  classical
  have hsum : (∑ u : U, x u)=0 := by simpa [classTest,dotProduct] using htest none
  by_cases h2 : Fintype.card U=2
  · obtain ⟨u,v,huv,he⟩ := Finset.card_eq_two.mp
      (show (Finset.univ : Finset U).card=2 by simpa using h2)
    have hall (z : U) : z=u ∨ z=v := by
      have h : z∈(Finset.univ : Finset U) := Finset.mem_univ _
      simpa [he] using h
    have hsum' : x u+x v=0 := by simpa only [he,Finset.sum_pair huv] using hsum
    have hp (i : I) : w u*classSubsetIndicator (S i) u*x u+
        w v*classSubsetIndicator (S i) v*x v=0 := by
      simpa only [classTest,dotProduct,he,Finset.sum_pair huv] using htest (some i)
    have hz : x u=0 ∧ x v=0 := by
      by_cases hsame : ∀ i, u∈S i ↔ v∈S i
      · by_cases hwuv : w u=w v
        · have heq : x u=x v := hx u v hwuv hsame
          constructor <;> linarith only [hsum',heq]
        · obtain ⟨i,hi⟩ := hS h2
          obtain ⟨z,hz⟩ := hi
          have hmem : u∈S i ∧ v∈S i := by
            rcases hall z with rfl|rfl
            · exact ⟨hz,(hsame i).mp hz⟩
            · exact ⟨(hsame i).mpr hz,hz⟩
          have hp' := hp i
          simp [classSubsetIndicator,hmem.1,hmem.2] at hp'
          have hprod : (w u-w v)*x u=0 := by
            rw [show x v = -x u by linarith only [hsum']] at hp'
            linarith only [hp']
          have hu : x u=0 := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hwuv)
          exact ⟨hu,by linarith only [hsum',hu]⟩
      · obtain ⟨i,hi⟩ := not_forall.mp hsame
        have hp' := hp i
        by_cases hu : u∈S i <;> by_cases hv : v∈S i
        · exact (hi (by simp [hu,hv])).elim
        · simp only [classSubsetIndicator,hu,hv,if_true,if_false,mul_one,mul_zero,
            zero_mul,add_zero,zero_add] at hp'
          have hu' := (mul_eq_zero.mp hp').resolve_left (ne_of_gt (hw u))
          exact ⟨hu',by linarith only [hsum',hu']⟩
        · simp only [classSubsetIndicator,hu,hv,if_true,if_false,mul_one,mul_zero,
            zero_mul,add_zero,zero_add] at hp'
          have hv' := (mul_eq_zero.mp hp').resolve_left (ne_of_gt (hw v))
          exact ⟨by linarith only [hsum',hv'],hv'⟩
        · exact (hi (by simp [hu,hv])).elim
    funext z
    rcases hall z with rfl|rfl
    · exact hz.1
    · exact hz.2
  · have h1 : Fintype.card U≤1 := by omega
    funext u
    have hc : ∀ v : U, v=u := fun v => Fintype.card_le_one_iff.mp h1 v u
    have he : (Finset.univ : Finset U)={u} := by
      ext v
      simp [hc v]
    simpa only [he,Finset.sum_singleton,Pi.zero_apply] using hsum

/-- The constant test and the weighted singleton-neighbour indicators
separate all allowable columns of a colour class of size at most three. -/
theorem classTest_separates (w : U → ℝ) (S : I → Finset U)
    (hw : ∀ u, 0<w u) (hU : Fintype.card U≤3)
    (hS : Fintype.card U=2 → ∃ i, (S i).Nonempty)
    (x : U → ℝ) (hx : x∈classRecoverySpace w S)
    (htest : ∀ i : Option I, classTest w S i ⬝ᵥ x=0) :
    x=0 := by
  by_cases h : Fintype.card U=3
  · exact classSpan_test_separates w S hw x
      (by simpa only [classRecoverySpace,h,if_true] using hx) (fun i => htest (some i))
  · exact pairSpace_test_separates w S hw (by omega) hS x
      (by simpa only [classRecoverySpace,h,if_false] using hx) htest

/-- Membership of a column in the recovery space of a triple. -/
theorem triple_column_mem_classRecoverySpace (w : U → ℝ) (S : I → Finset U)
    (hU : Fintype.card U=3) (x : U → ℝ)
    (h : x=0 ∨ ∃ i, x=classSubsetIndicator (S i)) :
    x∈classRecoverySpace w S := by
  rw [classRecoverySpace,if_pos hU]
  rcases h with rfl|⟨i,rfl⟩
  · exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨i,rfl⟩

/-- Membership of a column in the recovery space of a smaller class. -/
theorem small_column_mem_classRecoverySpace (w : U → ℝ) (S : I → Finset U)
    (hU : Fintype.card U≠3) (x : U → ℝ)
    (h : ∀ u v, w u=w v → (∀ i, u∈S i ↔ v∈S i) → x u=x v) :
    x∈classRecoverySpace w S := by
  rw [classRecoverySpace,if_neg hU]
  change ∀ u v, w u=w v → (∀ i, u∈S i ↔ v∈S i) → x u=x v
  exact h

end ClassTests

end GraphReconstruction
