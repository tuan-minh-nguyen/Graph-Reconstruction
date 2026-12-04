module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Monochromatic Godsil–McKay switching

We prove the finite colour-word identity of Section 3.2 using the switching matrix of
Godsil and McKay, *Constructing cospectral graphs* (1982), Construction 2.1 and Theorem 2.2.
The four vertices of the switching set are indexed by `Fin 4`. The other vertices are indexed
by `W`, and the full vertex set is `Fin 4 ⊕ W`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace GraphReconstruction

private theorem list_prod_conjugate {M C : Type*} [Monoid M] (Q : M) (hQ : Q * Q = 1)
    (f g : C → M) (hfg : ∀ a, f a = Q * g a * Q) (as : List C) :
    (as.map f).prod = Q * (as.map g).prod * Q := by
  induction as with
  | nil => simpa using hQ.symm
  | cons a as ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, hfg a, ih]
      calc
        _ = (Q * g a) * ((Q * Q) * (as.map g).prod) * Q := by simp only [mul_assoc]
        _ = _ := by
          rw [hQ, one_mul]
          simp only [mul_assoc]

section ColourWords

variable {V C R : Type*} [Fintype V] [DecidableEq V] [DecidableEq C] [Semiring R]

/-- The diagonal matrix whose entry at `v` is one precisely when `ξ v = a`. -/
def colourIndicator (ξ : V → C) (a : C) : Matrix V V R :=
  Matrix.diagonal fun v => if ξ v = a then 1 else 0

/-- The matrix product for the word with first colour `a` and remaining colours `as`,
using the transition matrix `P` between successive colour indicators. -/
def colourWordMatrix (ξ : V → C) (P : Matrix V V R) (a : C) (as : List C) : Matrix V V R :=
  colourIndicator ξ a * (as.map fun b => P * colourIndicator ξ b).prod

/-- The matrix expression for the probability of the initial colour word `a :: as` when
the walk starts at `root` and has transition matrix `P`. -/
def colourWordProbability (ξ : V → C) (P : Matrix V V R) (root : V) (a : C) (as : List C) : R :=
  (colourWordMatrix ξ P a as *ᵥ (1 : V → R)) root

@[simp] theorem colourWordProbability_nil (ξ : V → C) (P : Matrix V V R) (root : V) (a : C) :
    colourWordProbability ξ P root a [] = if ξ root = a then 1 else 0 := by
  simp [colourWordProbability, colourWordMatrix, colourIndicator, Matrix.mulVec_diagonal]

/-- We condition on the first step when the word contains at least two colours. -/
theorem colourWordProbability_cons (ξ : V → C) (P : Matrix V V R) (root : V) (a b : C)
    (as : List C) :
    colourWordProbability ξ P root a (b :: as) =
      (if ξ root = a then 1 else 0) * ∑ v, P root v * colourWordProbability ξ P v b as := by
  have hword : colourWordMatrix ξ P a (b :: as) =
      colourIndicator ξ a * (P * colourWordMatrix ξ P b as) := by
    simp only [colourWordMatrix, List.map_cons, List.prod_cons, mul_assoc]
  unfold colourWordProbability
  rw [hword, ← Matrix.mulVec_mulVec, colourIndicator, Matrix.mulVec_diagonal,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_apply_eq_sum]

/-- Using the same involution for the transition matrix and all colour indicators, we
conjugate the matrix product for every finite colour word. -/
theorem colourWordMatrix_conjugate (ξ : V → C) (P Q : Matrix V V R) (hQ : Q * Q = 1)
    (hξ : ∀ a : C, Q * colourIndicator ξ a = colourIndicator ξ a * Q) (a : C) (as : List C) :
    colourWordMatrix ξ (Q * P * Q) a as = Q * colourWordMatrix ξ P a as * Q := by
  have hstep (b : C) :
      Q * P * Q * colourIndicator ξ b = Q * (P * colourIndicator ξ b) * Q := by
    rw [mul_assoc (Q * P), hξ b]
    simp only [mul_assoc]
  unfold colourWordMatrix
  rw [list_prod_conjugate Q hQ _ _ hstep]
  calc
    _ = (colourIndicator ξ a * Q) * (as.map fun b => P * colourIndicator ξ b).prod * Q := by
      simp only [mul_assoc]
    _ = _ := by rw [← hξ a, mul_assoc Q]

/-- Using the fixed row at `root` and the fixed column of ones, we obtain equality of the
probabilities of every initial colour word. -/
theorem colourWordProbability_eq_of_conjugate (ξ : V → C) (P Q : Matrix V V R)
    (hQ : Q * Q = 1) (hξ : ∀ a : C, Q * colourIndicator ξ a = colourIndicator ξ a * Q)
    (root : V) (hroot : Q.row root = (1 : Matrix V V R).row root)
    (hones : Q *ᵥ (1 : V → R) = 1) (a : C) (as : List C) :
    colourWordProbability ξ (Q * P * Q) root a as = colourWordProbability ξ P root a as := by
  unfold colourWordProbability
  rw [colourWordMatrix_conjugate ξ P Q hQ hξ, ← Matrix.mulVec_mulVec, hones,
    ← Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_apply, hroot, ← Matrix.mulVec_apply, Matrix.one_mulVec]

end ColourWords

noncomputable section FourSwitch

variable {W C : Type*}

/-- The block `J / 2 - I` on the four vertices of the switching set, with every entry
of `J` equal to one. -/
def fourSwitchBlock : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (fun _ _ => 1 / 2) - 1

/-- The block diagonal matrix with `fourSwitchBlock` on the switching set and the
identity on its complement `W`. -/
def fourSwitchMatrix (W : Type*) [DecidableEq W] : Matrix (Fin 4 ⊕ W) (Fin 4 ⊕ W) ℝ :=
  Matrix.fromBlocks fourSwitchBlock 0 0 1

theorem fourSwitchBlock_transpose : fourSwitchBlockᵀ = fourSwitchBlock := by
  rw [fourSwitchBlock, Matrix.transpose_sub, Matrix.transpose_one]
  rfl

theorem fourSwitchBlock_mulVec (z : Fin 4 → ℝ) (i : Fin 4) :
    (fourSwitchBlock *ᵥ z) i = (1 / 2) * (∑ j, z j) - z i := by
  rw [fourSwitchBlock, Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec,
    Matrix.mulVec_apply_eq_sum]
  simp only [Matrix.of_apply, Finset.mul_sum]

private theorem fourSwitchBlock_mulVec_constant (c : ℝ) :
    fourSwitchBlock *ᵥ (fun _ => c) = fun _ => c := by
  funext i
  rw [fourSwitchBlock_mulVec]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, show (1 / 2 : ℝ) * ((4 : ℕ) : ℝ) = 2 by norm_num, two_mul,
    add_sub_cancel_right]

theorem fourSwitchBlock_mulVec_one : fourSwitchBlock *ᵥ (1 : Fin 4 → ℝ) = 1 :=
  fourSwitchBlock_mulVec_constant 1

theorem fourSwitchBlock_mul_self : fourSwitchBlock * fourSwitchBlock = 1 := by
  ext i j
  change (fourSwitchBlock *ᵥ (fun k => fourSwitchBlock k j)) i = _
  rw [fourSwitchBlock_mulVec]
  have hrow : (fun k => fourSwitchBlock k j) = fourSwitchBlock j :=
    congrFun fourSwitchBlock_transpose j
  have hsum : ∑ k, fourSwitchBlock k j = 1 := by
    simpa only [hrow, Matrix.mulVec_apply_eq_sum, Pi.one_apply, mul_one] using
      congrFun fourSwitchBlock_mulVec_one j
  rw [hsum]
  simp [fourSwitchBlock]

/-- We complement the columns of the incidence block `M` with sum two and keep its other
columns. In the switch from Section 3.2, each of those other columns is zero. -/
def switchedIncidence (M : Matrix (Fin 4) W ℝ) : Matrix (Fin 4) W ℝ :=
  Matrix.of fun i j => if (∑ k, M k j) = 2 then 1 - M i j else M i j

theorem fourSwitchBlock_mul_incidence (M : Matrix (Fin 4) W ℝ)
    (hM : ∀ j, (∀ i, M i j = 0) ∨ ∑ i, M i j = 2) :
    fourSwitchBlock * M = switchedIncidence M := by
  ext i j
  change (fourSwitchBlock *ᵥ (fun k => M k j)) i = _
  rw [fourSwitchBlock_mulVec]
  rcases hM j with h | h
  · norm_num [switchedIncidence, h]
  · norm_num [switchedIncidence, h]

variable [DecidableEq W]

theorem fourSwitchMatrix_transpose : (fourSwitchMatrix W)ᵀ = fourSwitchMatrix W := by
  simp only [fourSwitchMatrix, Matrix.fromBlocks_transpose, fourSwitchBlock_transpose,
    Matrix.transpose_zero, Matrix.transpose_one]

theorem fourSwitchMatrix_row_outside (root : W) :
    (fourSwitchMatrix W).row (Sum.inr root) = (1 : Matrix (Fin 4 ⊕ W) (Fin 4 ⊕ W) ℝ).row
      (Sum.inr root) := by
  funext j
  cases j <;> simp [fourSwitchMatrix, Matrix.row, Matrix.one_apply]

variable [Fintype W]

theorem fourSwitchMatrix_mul_self : fourSwitchMatrix W * fourSwitchMatrix W = 1 := by
  simp [fourSwitchMatrix, Matrix.fromBlocks_multiply, fourSwitchBlock_mul_self]

theorem fourSwitchMatrix_mulVec_eq_of_constant (z : Fin 4 ⊕ W → ℝ) (c : ℝ)
    (hz : ∀ i : Fin 4, z (Sum.inl i) = c) : fourSwitchMatrix W *ᵥ z = z := by
  rw [fourSwitchMatrix, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec,
    Matrix.one_mulVec, add_zero, zero_add]
  funext i
  cases i with
  | inl i =>
      change (fourSwitchBlock *ᵥ (z ∘ Sum.inl)) i = z (Sum.inl i)
      have hconstant : z ∘ Sum.inl = (fun _ : Fin 4 => c) := funext hz
      rw [hconstant, fourSwitchBlock_mulVec_constant]
      exact (hz i).symm
  | inr i => rfl

theorem fourSwitchMatrix_mulVec_one : fourSwitchMatrix W *ᵥ (1 : Fin 4 ⊕ W → ℝ) = 1 :=
  fourSwitchMatrix_mulVec_eq_of_constant 1 1 fun _ => rfl

theorem fourSwitchMatrix_mul_diagonal (d : Fin 4 ⊕ W → ℝ) (c : ℝ)
    (hd : ∀ i : Fin 4, d (Sum.inl i) = c) :
    fourSwitchMatrix W * Matrix.diagonal d = Matrix.diagonal d * fourSwitchMatrix W := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  cases i with
  | inl i =>
      cases j with
      | inl j => simp only [hd, mul_comm]
      | inr j => simp [fourSwitchMatrix]
  | inr i =>
      cases j with
      | inl j => simp [fourSwitchMatrix]
      | inr j =>
          by_cases hij : i = j
          · subst j
            exact mul_comm _ _
          · simp [fourSwitchMatrix, Matrix.one_apply_ne hij]

variable [DecidableEq C]

theorem fourSwitchMatrix_mul_colourIndicator (ξ : Fin 4 ⊕ W → C) (c a : C)
    (hξ : ∀ i : Fin 4, ξ (Sum.inl i) = c) :
    fourSwitchMatrix W * colourIndicator ξ a = colourIndicator ξ a * fourSwitchMatrix W := by
  unfold colourIndicator
  exact fourSwitchMatrix_mul_diagonal _ (if c = a then 1 else 0) fun i => by rw [hξ i]

/-- With no adjacency within the switching set, we conjugate the full adjacency matrix
by switching its incidence with the other vertices. -/
theorem fourSwitchMatrix_mul_adjacency_mul (M : Matrix (Fin 4) W ℝ) (A₀ : Matrix W W ℝ)
    (hM : ∀ j, (∀ i, M i j = 0) ∨ ∑ i, M i j = 2) :
    fourSwitchMatrix W * Matrix.fromBlocks 0 M Mᵀ A₀ * fourSwitchMatrix W =
      Matrix.fromBlocks 0 (switchedIncidence M) (switchedIncidence M)ᵀ A₀ := by
  have htranspose : Mᵀ * fourSwitchBlock = (switchedIncidence M)ᵀ := by
    rw [← fourSwitchBlock_mul_incidence M hM, Matrix.transpose_mul, fourSwitchBlock_transpose]
  simp only [fourSwitchMatrix, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, fourSwitchBlock_mul_incidence M hM,
    htranspose]

/-- We form the simple random walk transition matrix on a graph by dividing each row of
its adjacency matrix `A` by the corresponding vertex degree. -/
def rowNormalizedAdjacency {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    Matrix V V ℝ :=
  Matrix.diagonal (fun v => ((A *ᵥ (1 : V → ℝ)) v)⁻¹) * A

theorem rowNormalizedAdjacency_apply {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (i j : V) : rowNormalizedAdjacency A i j = A i j / (∑ k, A i k) := by
  simp only [rowNormalizedAdjacency, Matrix.diagonal_mul, Matrix.mulVec_apply_eq_sum,
    Pi.one_apply, mul_one, div_eq_mul_inv, mul_comm]

/-- When the degrees are constant on the switching set, we use the same conjugation
for the adjacency and transition matrices. -/
theorem rowNormalizedAdjacency_fourSwitch (A : Matrix (Fin 4 ⊕ W) (Fin 4 ⊕ W) ℝ) (d : ℝ)
    (hd : ∀ i : Fin 4, (A *ᵥ (1 : Fin 4 ⊕ W → ℝ)) (Sum.inl i) = d) :
    rowNormalizedAdjacency (fourSwitchMatrix W * A * fourSwitchMatrix W) =
      fourSwitchMatrix W * rowNormalizedAdjacency A * fourSwitchMatrix W := by
  have hdegrees : (fourSwitchMatrix W * A * fourSwitchMatrix W) *ᵥ (1 : Fin 4 ⊕ W → ℝ) =
      A *ᵥ (1 : Fin 4 ⊕ W → ℝ) := by
    rw [← Matrix.mulVec_mulVec, fourSwitchMatrix_mulVec_one, ← Matrix.mulVec_mulVec]
    exact fourSwitchMatrix_mulVec_eq_of_constant _ d hd
  have hdiagonal := fourSwitchMatrix_mul_diagonal (W := W)
    (fun v => ((A *ᵥ (1 : Fin 4 ⊕ W → ℝ)) v)⁻¹) d⁻¹ (fun i => by rw [hd i])
  simp only [rowNormalizedAdjacency, hdegrees, ← mul_assoc, hdiagonal]

/-- We obtain the same probability for each finite initial colour word before and after
a four-vertex switch, with constant colour and constant degree on the switching set
and a starting vertex outside it. -/
theorem colourWordProbability_eq_of_monochromaticSwitch
    (ξ : Fin 4 ⊕ W → C) (c : C) (hξ : ∀ i : Fin 4, ξ (Sum.inl i) = c)
    (M : Matrix (Fin 4) W ℝ) (A₀ : Matrix W W ℝ)
    (hM : ∀ j, (∀ i, M i j = 0) ∨ ∑ i, M i j = 2)
    (d : ℝ) (hd : ∀ i : Fin 4, ∑ j, M i j = d) (root : W) (a : C) (as : List C) :
    colourWordProbability ξ
        (rowNormalizedAdjacency
          (Matrix.fromBlocks 0 (switchedIncidence M) (switchedIncidence M)ᵀ A₀))
        (Sum.inr root) a as =
      colourWordProbability ξ (rowNormalizedAdjacency (Matrix.fromBlocks 0 M Mᵀ A₀))
        (Sum.inr root) a as := by
  have hdegree (i : Fin 4) :
      (Matrix.fromBlocks 0 M Mᵀ A₀ *ᵥ (1 : Fin 4 ⊕ W → ℝ)) (Sum.inl i) = d := by
    rw [Matrix.fromBlocks_mulVec]
    change
      ((0 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ (1 : Fin 4 → ℝ) + M *ᵥ (1 : W → ℝ)) i = d
    simpa only [Matrix.zero_mulVec, zero_add, Matrix.mulVec_apply_eq_sum, Pi.one_apply, mul_one]
      using hd i
  rw [← fourSwitchMatrix_mul_adjacency_mul M A₀ hM,
    rowNormalizedAdjacency_fourSwitch _ d hdegree]
  exact colourWordProbability_eq_of_conjugate ξ _ _ fourSwitchMatrix_mul_self
    (fun b => fourSwitchMatrix_mul_colourIndicator ξ c b hξ) (Sum.inr root)
    (fourSwitchMatrix_row_outside root) fourSwitchMatrix_mulVec_one a as

end FourSwitch

end GraphReconstruction
