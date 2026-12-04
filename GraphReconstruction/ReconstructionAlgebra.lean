module

public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Linear algebra for recovery from short words

We prove the weighted pairing determines the matrix of adjacencies between groups.
We also compute the rank of the matrix of weighted products of neighbour-colour probabilities.
-/

public section

namespace GraphReconstruction

open scoped BigOperators Matrix

private theorem eq_zero_of_dotProduct_diagonal_mulVec_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {w x : ι → ℝ}
    (hw : ∀ i, 0 < w i) (h : (Matrix.diagonal w *ᵥ x) ⬝ᵥ x = 0) : x = 0 := by
  simp only [dotProduct, Matrix.mulVec_diagonal, mul_assoc] at h
  have hTerms : ∀ i ∈ (Finset.univ : Finset ι), w i * (x i * x i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hw i).le (mul_self_nonneg (x i))).mp h
  funext i
  exact eq_zero_of_mul_self_eq_zero
    ((mul_eq_zero.mp (hTerms i (Finset.mem_univ i))).resolve_left (ne_of_gt (hw i)))

private theorem mulVec_mem_of_col_mem
    {ι κ : Type*} [Fintype κ] {H : Submodule ℝ (ι → ℝ)} {B : Matrix ι κ ℝ}
    (hCols : ∀ j, B.col j ∈ H) (x : κ → ℝ) : B *ᵥ x ∈ H := by
  have hRange : LinearMap.range B.mulVecLin ≤ H := by
    rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hCols j
  exact hRange ⟨x, rfl⟩

/-- If the columns of `B` lie in `Ha` and the rows lie in `Hb`, and the pairing of `B`
vanishes on the images of these subspaces under positive diagonal matrices, then `B = 0`. -/
theorem eq_zero_of_weighted_pairing_eq_zero
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Ha : Submodule ℝ (ι → ℝ)} {Hb : Submodule ℝ (κ → ℝ)} {B : Matrix ι κ ℝ}
    {wa : ι → ℝ} {wb : κ → ℝ} (hwa : ∀ i, 0 < wa i) (hwb : ∀ j, 0 < wb j)
    (hCols : ∀ j, B.col j ∈ Ha) (hRows : ∀ i, B.row i ∈ Hb)
    (hPair : ∀ x ∈ Ha, ∀ y ∈ Hb,
      (Matrix.diagonal wa *ᵥ x) ⬝ᵥ (B *ᵥ (Matrix.diagonal wb *ᵥ y)) = 0) : B = 0 := by
  have hMulVec (y : κ → ℝ) (hy : y ∈ Hb) : B *ᵥ (Matrix.diagonal wb *ᵥ y) = 0 := by
    have hImage : B *ᵥ (Matrix.diagonal wb *ᵥ y) ∈ Ha := mulVec_mem_of_col_mem hCols _
    exact eq_zero_of_dotProduct_diagonal_mulVec_eq_zero hwa (hPair _ hImage y hy)
  have hTranspose (z : ι → ℝ) : Bᵀ *ᵥ z = 0 := by
    have hImage : Bᵀ *ᵥ z ∈ Hb := mulVec_mem_of_col_mem
      (by simpa only [Matrix.col_transpose] using hRows) z
    apply eq_zero_of_dotProduct_diagonal_mulVec_eq_zero hwb
    rw [Matrix.dotProduct_transpose_mulVec, hMulVec _ hImage, dotProduct_zero]
  have hZero : Bᵀ = 0 := Matrix.ext_of_mulVec_single fun i ↦ by
    rw [Matrix.zero_mulVec]
    exact hTranspose (Pi.single i 1)
  simpa only [Matrix.transpose_transpose, Matrix.transpose_zero] using
    congrArg Matrix.transpose hZero

/-- We recover a matrix with columns in `Ha` and rows in `Hb` from its pairings of
vectors in `Sa` and `Sb`, whose spans are the images under the two positive diagonal maps. -/
theorem eq_of_weighted_pairing_eq_on_spanning_sets
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Ha : Submodule ℝ (ι → ℝ)} {Hb : Submodule ℝ (κ → ℝ)}
    {Sa : Set (ι → ℝ)} {Sb : Set (κ → ℝ)} {B₁ B₂ : Matrix ι κ ℝ}
    {wa : ι → ℝ} {wb : κ → ℝ} (hwa : ∀ i, 0 < wa i) (hwb : ∀ j, 0 < wb j)
    (hSpanA : Submodule.span ℝ Sa = Ha.map (Matrix.diagonal wa).mulVecLin)
    (hSpanB : Submodule.span ℝ Sb = Hb.map (Matrix.diagonal wb).mulVecLin)
    (hCols₁ : ∀ j, B₁.col j ∈ Ha) (hCols₂ : ∀ j, B₂.col j ∈ Ha)
    (hRows₁ : ∀ i, B₁.row i ∈ Hb) (hRows₂ : ∀ i, B₂.row i ∈ Hb)
    (hPair : ∀ x ∈ Sa, ∀ y ∈ Sb, x ⬝ᵥ (B₁ *ᵥ y) = x ⬝ᵥ (B₂ *ᵥ y)) : B₁ = B₂ := by
  have hSpanPair (x : ι → ℝ) (hx : x ∈ Submodule.span ℝ Sa)
      (y : κ → ℝ) (hy : y ∈ Submodule.span ℝ Sb) : x ⬝ᵥ ((B₁ - B₂) *ᵥ y) = 0 := by
    refine Submodule.span_induction₂ (p := fun u v _ _ ↦ u ⬝ᵥ ((B₁ - B₂) *ᵥ v) = 0)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
    · intro u v hu hv
      simpa only [Matrix.sub_mulVec, dotProduct_sub, sub_eq_zero] using hPair u hu v hv
    · intros
      exact zero_dotProduct _
    · intros
      simp only [Matrix.mulVec_zero, dotProduct_zero]
    · intro _ _ _ _ _ _ hu hv
      rw [add_dotProduct, hu, hv, add_zero]
    · intro _ _ _ _ _ _ hu hv
      rw [Matrix.mulVec_add, dotProduct_add, hu, hv, add_zero]
    · intro _ _ _ _ _ hu
      rw [smul_dotProduct, hu, smul_zero]
    · intro _ _ _ _ _ hu
      rw [Matrix.mulVec_smul, dotProduct_smul, hu, smul_zero]
  apply sub_eq_zero.mp
  refine eq_zero_of_weighted_pairing_eq_zero (Ha := Ha) (Hb := Hb) hwa hwb ?_ ?_ ?_
  · intro j
    exact Ha.sub_mem (hCols₁ j) (hCols₂ j)
  · intro i
    exact Hb.sub_mem (hRows₁ i) (hRows₂ i)
  · intro x hx y hy
    refine hSpanPair _ ?_ _ ?_
    · rw [hSpanA]
      exact Submodule.mem_map_of_mem hx
    · rw [hSpanB]
      exact Submodule.mem_map_of_mem hy

/-- The matrix with entry `∑ v, d v * q v b * q v c` at colours `b, c`, where `q v`
is the neighbour-colour probability vector of `v` and `d v` is its degree. -/
@[expose] noncomputable def weightedGramMatrix {ι κ : Type*} [Fintype ι]
    (d : ι → ℝ) (q : ι → κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun b c ↦ ∑ v, d v * q v b * q v c

@[simp] theorem weightedGramMatrix_apply {ι κ : Type*} [Fintype ι]
    (d : ι → ℝ) (q : ι → κ → ℝ) (b c : κ) :
    weightedGramMatrix d q b c = ∑ v, d v * q v b * q v c := rfl

private theorem weightedGramMatrix_eq_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (q : ι → κ → ℝ) :
    weightedGramMatrix d q = (Matrix.of q)ᵀ * (Matrix.diagonal d * Matrix.of q) := by
  ext b c
  rw [weightedGramMatrix_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Matrix.transpose_apply, Matrix.diagonal_mul]
  change d v * q v b * q v c = q v b * (d v * q v c)
  ac_rfl

private theorem rank_transpose_diagonal_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (Q : Matrix ι κ ℝ) {d : ι → ℝ} (hd : ∀ v, 0 < d v) :
    (Qᵀ * (Matrix.diagonal d * Q)).rank = Q.rank := by
  have hKer : LinearMap.ker (Qᵀ * (Matrix.diagonal d * Q)).mulVecLin =
      LinearMap.ker Q.mulVecLin := by
    ext z
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
    constructor
    · intro hz
      apply eq_zero_of_dotProduct_diagonal_mulVec_eq_zero hd
      rw [← Matrix.dotProduct_transpose_mulVec Q z, hz, dotProduct_zero]
    · intro hz
      rw [hz, Matrix.mulVec_zero, Matrix.mulVec_zero]
  unfold Matrix.rank
  refine add_left_injective (Module.finrank ℝ (LinearMap.ker Q.mulVecLin)) ?_
  dsimp only
  calc
    _ = Module.finrank ℝ (κ → ℝ) := by
      rw [← hKer, LinearMap.finrank_range_add_finrank_ker]
    _ = _ := (LinearMap.finrank_range_add_finrank_ker Q.mulVecLin).symm

/-- With positive weights, the rank of the weighted Gram matrix is the dimension of the
span of the vectors `q v`. -/
theorem weightedGramMatrix_rank {ι κ : Type*} [Fintype ι] [Fintype κ]
    (d : ι → ℝ) (q : ι → κ → ℝ) (hd : ∀ v, 0 < d v) :
    (weightedGramMatrix d q).rank = Module.finrank ℝ (Submodule.span ℝ (Set.range q)) := by
  classical
  rw [weightedGramMatrix_eq_mul, rank_transpose_diagonal_mul _ hd]
  exact Matrix.rank_eq_finrank_span_row (Matrix.of q)

/-- For a nonempty family of vectors of coordinate sum one, the positively weighted Gram
matrix has rank one if and only if all the vectors are equal. -/
theorem weightedGramMatrix_rank_eq_one_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    (d : ι → ℝ) (q : ι → κ → ℝ) (hd : ∀ v, 0 < d v) (hq : ∀ v, ∑ b, q v b = 1) :
    (weightedGramMatrix d q).rank = 1 ↔ ∀ u v, q u = q v := by
  obtain ⟨v₀⟩ := ‹Nonempty ι›
  have hNonzero : q v₀ ≠ 0 := by
    intro hZero
    have hSum := hq v₀
    simp only [hZero, Pi.zero_apply, Finset.sum_const_zero] at hSum
    exact zero_ne_one hSum
  rw [weightedGramMatrix_rank d q hd]
  constructor
  · intro hRank
    have hSpan : Submodule.span ℝ (Set.range q) = Submodule.span ℝ {q v₀} :=
      eq_span_singleton_of_mem_of_finrank_eq_one hRank
        (Submodule.subset_span (Set.mem_range_self v₀)) hNonzero
    have hEqual (v : ι) : q v = q v₀ := by
      have hv : q v ∈ Submodule.span ℝ (Set.range q) :=
        Submodule.subset_span (Set.mem_range_self v)
      rw [hSpan] at hv
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hv
      have hOne : r = 1 := calc
        r = ∑ b, (r • q v₀) b := by
          simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hq v₀, mul_one]
        _ = 1 := by rw [hr, hq]
      simpa only [hOne, one_smul] using hr.symm
    intro u v
    exact (hEqual u).trans (hEqual v).symm
  · intro hEqual
    have hRange : Set.range q = {q v₀} := by
      refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (Set.mem_range_self v₀))
      rintro _ ⟨v, rfl⟩
      exact Set.mem_singleton_iff.mpr (hEqual v v₀)
    rw [hRange]
    exact finrank_span_singleton hNonzero

end GraphReconstruction
