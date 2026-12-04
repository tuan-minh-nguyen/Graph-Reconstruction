module

public import GraphReconstruction.ObservationLaw
public import GraphReconstruction.Switching
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Tactic

/-!
# Finite words of the actual observation law

We identify the probabilities of finite initial words of the simple random
walk constructed in ObservationLaw with the matrix expressions in Switching.
We first retain the final vertex and use the recursion for finite paths.
-/

@[expose] public section

open Finset Function MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators Matrix ENNReal

namespace GraphReconstruction

abbrev InitialPath (V : Type*) (t : ℕ) := (i : Finset.Iic t) → V

def initialLast {V : Type*} {t : ℕ} (x : InitialPath V t) : V :=
  x ⟨t, by simp⟩

def initialRestrict {V : Type*} {t : ℕ} (x : InitialPath V (t+1)) : InitialPath V t :=
  Finset.restrict₂ (π := fun _ : ℕ => V) (Finset.Iic_subset_Iic.2 (Nat.le_succ t)) x

def initialAppend {V : Type*} {t : ℕ} (x : InitialPath V t) (v : V) :
    InitialPath V (t+1) :=
  fun i => if h : i.val ≤ t then x ⟨i.val, Finset.mem_Iic.mpr h⟩ else v

@[simp] theorem initialRestrict_append {V : Type*} {t : ℕ}
    (x : InitialPath V t) (v : V) :
    initialRestrict (initialAppend x v) = x := by
  funext i
  simp [initialRestrict, initialAppend, Finset.mem_Iic.mp i.property]

@[simp] theorem initialLast_append {V : Type*} {t : ℕ}
    (x : InitialPath V t) (v : V) :
    initialLast (initialAppend x v) = v := by
  simp [initialLast, initialAppend]

@[simp] theorem initialAppend_restrict_last {V : Type*} {t : ℕ}
    (x : InitialPath V (t+1)) :
    initialAppend (initialRestrict x) (initialLast x) = x := by
  funext i
  by_cases hi : i.val ≤ t
  · simp [initialAppend, initialRestrict, hi]
  · have he : i = (⟨t+1, by simp⟩ : Finset.Iic (t+1)) := by
      apply Subtype.ext
      have h := Finset.mem_Iic.mp i.property
      exact show i.val = t + 1 by omega
    subst i
    simp [initialAppend, initialLast]

/-- A path on 0,...,t+1 is equivalent to a path on 0,...,t and its new vertex. -/
def initialSplitEquiv (V : Type*) (t : ℕ) :
    InitialPath V (t+1) ≃ InitialPath V t × V where
  toFun x := (initialRestrict x, initialLast x)
  invFun q := initialAppend q.1 q.2
  left_inv := initialAppend_restrict_last
  right_inv q := Prod.ext (initialRestrict_append q.1 q.2) (initialLast_append q.1 q.2)

theorem initialColour_append_iff {V C : Type*} (ξ : V → C) {t : ℕ}
    (x : InitialPath V t) (v : V) (a : InitialPath C (t+1)) :
    (fun i => ξ (initialAppend x v i)) = a ↔
      (fun i => ξ (x i)) = initialRestrict a ∧ ξ v = initialLast a := by
  constructor
  · intro h
    constructor
    · funext i
      have he := congrFun h ⟨i.val, Finset.mem_Iic.mpr
        ((Finset.mem_Iic.mp i.property).trans (Nat.le_succ t))⟩
      simpa [initialAppend, initialRestrict, Finset.mem_Iic.mp i.property] using he
    · have he := congrFun h ⟨t+1, by simp⟩
      simpa [initialAppend, initialLast] using he
  · rintro ⟨h,hv⟩
    funext i
    by_cases hi : i.val ≤ t
    · have he := congrFun h ⟨i.val, Finset.mem_Iic.mpr hi⟩
      simpa [initialAppend, initialRestrict, hi] using he
    · have he : i = (⟨t+1, by simp⟩ : Finset.Iic (t+1)) := by
        apply Subtype.ext
        have hh := Finset.mem_Iic.mp i.property
        exact show i.val = t + 1 by omega
      subst i
      simpa [initialAppend, initialLast] using hv

variable {n : ℕ} [Nontrivial (Fin n)]

/-- The actual one-step transition matrix. -/
noncomputable def actualTransitionMatrix (G : RootedGraph n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun v w => (walkStepMeasure G v {w}).toReal)

/-- The real-valued probability of an individual finite path. -/
noncomputable def initialPathMass (G : RootedGraph n) (t : ℕ)
    (x : InitialPath (Fin n) t) : ℝ :=
  ((walkTrajectory G).map (frestrictLe t) {x}).toReal

theorem initialPathMass_append (G : RootedGraph n) (t : ℕ)
    (x : InitialPath (Fin n) t) (v : Fin n) :
    initialPathMass G (t+1) (initialAppend x v) =
      initialPathMass G t x * actualTransitionMatrix G (initialLast x) v := by
  unfold initialPathMass
  rw [walkTrajectory_prefix_succ, ENNReal.toReal_mul]
  have hr := initialRestrict_append x v
  have hl := initialLast_append x v
  change ((walkTrajectory G).map (frestrictLe t)
      {initialRestrict (initialAppend x v)}).toReal *
    (walkStepMeasure G (initialLast (initialRestrict (initialAppend x v)))
      {initialLast (initialAppend x v)}).toReal = _
  rw [hr,hl]
  rfl

/-- Probability of the given finite colour word and the given final vertex. -/
noncomputable def initialWordEndMass {C : Type*} [DecidableEq C]
    (G : RootedGraph n) (ξ : Fin n → C) (t : ℕ) (a : InitialPath C t) (v : Fin n) : ℝ :=
  ∑ x : InitialPath (Fin n) t,
    if colourPrefixMap ξ t x = a ∧ initialLast x = v then initialPathMass G t x else 0

theorem initialWordEndMass_zero {C : Type*} [DecidableEq C]
    (G : RootedGraph n) (ξ : Fin n → C) (a : InitialPath C 0) (v : Fin n) :
    initialWordEndMass G ξ 0 a v =
      if G.root = v ∧ ξ G.root = initialLast a then 1 else 0 := by
  classical
  unfold initialWordEndMass
  let x₀ : InitialPath (Fin n) 0 := fun _ => G.root
  have hmass (x : InitialPath (Fin n) 0) :
      initialPathMass G 0 x = if x = x₀ then 1 else 0 := by
    unfold initialPathMass
    rw [walkTrajectory_prefix_zero]
    split_ifs <;> simp
  simp_rw [hmass]
  rw [Finset.sum_eq_single x₀]
  · have hc : colourPrefixMap ξ 0 x₀ = a ↔ ξ G.root = initialLast a := by
      constructor
      · intro h
        exact congrFun h ⟨0, by simp⟩
      · intro h
        funext i
        have he : i = (⟨0, by simp⟩ : Finset.Iic 0) := by
          apply Subtype.ext
          have hi := Finset.mem_Iic.mp i.property
          exact show i.val = 0 by omega
        subst i
        exact h
    simp [hc, initialLast, x₀, and_comm]
    split_ifs with h
    · rcases h with ⟨rfl, hcol⟩
      simp [hcol]
    · simp [h]
  · intro x _ hx
    simp [hx]
  · simp

/-- The last-vertex probability satisfies the matrix recursion. -/
theorem initialWordEndMass_succ {C : Type*} [DecidableEq C]
    (G : RootedGraph n) (ξ : Fin n → C) (t : ℕ)
    (a : InitialPath C (t+1)) (v : Fin n) :
    initialWordEndMass G ξ (t+1) a v =
      (∑ u : Fin n, initialWordEndMass G ξ t (initialRestrict a) u *
        actualTransitionMatrix G u v) * (if ξ v = initialLast a then 1 else 0) := by
  classical
  let P := actualTransitionMatrix G
  let A : InitialPath (Fin n) t → Prop := fun x =>
    colourPrefixMap ξ t x = initialRestrict a
  let f : InitialPath (Fin n) t → ℝ := fun x =>
    if A x then initialPathMass G t x * P (initialLast x) v else 0
  have he : initialWordEndMass G ξ (t+1) a v =
      ∑ q : InitialPath (Fin n) t × Fin n,
        if (A q.1 ∧ ξ q.2 = initialLast a) ∧ q.2 = v then
          initialPathMass G t q.1 * P (initialLast q.1) q.2 else 0 := by
    unfold initialWordEndMass
    refine (Fintype.sum_equiv (initialSplitEquiv (Fin n) t).symm _ _ ?_).symm
    intro q
    change (if (A q.1 ∧ ξ q.2 = initialLast a) ∧ q.2 = v then
      initialPathMass G t q.1 * P (initialLast q.1) q.2 else 0) =
      (if colourPrefixMap ξ (t+1) (initialAppend q.1 q.2) = a ∧
        initialLast (initialAppend q.1 q.2) = v then
          initialPathMass G (t+1) (initialAppend q.1 q.2) else 0)
    rw [initialLast_append, initialPathMass_append]
    have hc := initialColour_append_iff ξ q.1 q.2 a
    change colourPrefixMap ξ (t+1) (initialAppend q.1 q.2) = a ↔
      A q.1 ∧ ξ q.2 = initialLast a at hc
    simp only [hc, P]
  have he' : (∑ q : InitialPath (Fin n) t × Fin n,
        if (A q.1 ∧ ξ q.2 = initialLast a) ∧ q.2 = v then
          initialPathMass G t q.1 * P (initialLast q.1) q.2 else 0) =
      (∑ x : InitialPath (Fin n) t, f x) *
        (if ξ v = initialLast a then 1 else 0) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single v]
    · by_cases h : A x <;> by_cases h' : ξ v = initialLast a <;> simp [f,h,h']
    · intro w _ hw
      simp [hw]
    · simp
  have hf : (∑ x : InitialPath (Fin n) t, f x) =
      ∑ u : Fin n, initialWordEndMass G ξ t (initialRestrict a) u * P u v := by
    unfold initialWordEndMass
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single (initialLast x)]
    · by_cases h : A x <;> simp [f,A,h]
    · intro u _ hu
      simp [Ne.symm hu]
    · simp
  rw [he,he',hf]

/-- All colours after time zero, in their time order. -/
def initialWordTail {C : Type*} (t : ℕ) (a : InitialPath C t) : List C :=
  List.ofFn fun i : Fin t => a ⟨i.val+1, Finset.mem_Iic.mpr (by omega)⟩

def initialWordFirst {C : Type*} {t : ℕ} (a : InitialPath C t) : C :=
  a ⟨0, by simp⟩

theorem initialWordTail_succ {C : Type*} (t : ℕ) (a : InitialPath C (t+1)) :
    initialWordTail (t+1) a =
      initialWordTail t (initialRestrict a) ++ [initialLast a] := by
  unfold initialWordTail
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

theorem initialWordMatrix_succ {C : Type*} [DecidableEq C]
    (G : RootedGraph n) (ξ : Fin n → C) (t : ℕ) (a : InitialPath C (t+1)) :
    colourWordMatrix ξ (actualTransitionMatrix G) (initialWordFirst a)
        (initialWordTail (t+1) a) =
      colourWordMatrix ξ (actualTransitionMatrix G) (initialWordFirst (initialRestrict a))
        (initialWordTail t (initialRestrict a)) *
        actualTransitionMatrix G * colourIndicator ξ (initialLast a) := by
  rw [initialWordTail_succ]
  have he : initialWordFirst a = initialWordFirst (initialRestrict a) := rfl
  rw [he]
  simp [colourWordMatrix, mul_assoc]

/-- The matrix entry is the joint probability of the word and the final vertex,
for the actual walk started at the root. -/
theorem initialWordEndMass_eq_matrix {C : Type*} [DecidableEq C]
    (G : RootedGraph n) (ξ : Fin n → C) (t : ℕ) (a : InitialPath C t) (v : Fin n) :
    initialWordEndMass G ξ t a v =
      colourWordMatrix ξ (actualTransitionMatrix G) (initialWordFirst a)
        (initialWordTail t a) G.root v := by
  induction t generalizing v with
  | zero =>
    rw [initialWordEndMass_zero]
    have hfirst : initialWordFirst a = initialLast a := rfl
    rw [hfirst]
    by_cases h : G.root = v
    · subst v
      simp [colourWordMatrix, initialWordTail, colourIndicator, Matrix.diagonal_apply]
    · simp [colourWordMatrix, initialWordTail, colourIndicator, Matrix.diagonal_apply,h]
  | succ t ih =>
    rw [initialWordEndMass_succ, initialWordMatrix_succ]
    unfold colourIndicator
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp_rw [ih]

/-- Summation over the final vertex removes the last-vertex condition. -/
theorem initialWordEndMass_sum {C : Type*} [DecidableEq C] [MeasurableSpace C]
    [MeasurableSingletonClass C] (G : RootedGraph n) (ξ : Fin n → C)
    (t : ℕ) (a : InitialPath C t) :
    ∑ v : Fin n, initialWordEndMass G ξ t a v =
      ((fixedColourRecordLaw G ξ).map (frestrictLe t) {a}).toReal := by
  classical
  rw [fixedColourRecordLaw_prefix_sum, ENNReal.toReal_sum]
  · unfold initialWordEndMass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single (initialLast x)]
    · by_cases h : colourPrefixMap ξ t x = a <;> simp [h,initialPathMass]
    · intro v _ hv
      simp [Ne.symm hv]
    · simp
  · intro x _
    split_ifs
    · exact measure_ne_top _ _
    · simp

/-- The finite initial colour-word formula for the actual probability law. -/
theorem fixedColourRecordLaw_prefix_toReal_eq_matrix {C : Type*} [DecidableEq C]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    (G : RootedGraph n) (ξ : Fin n → C) (t : ℕ) (a : InitialPath C t) :
    ((fixedColourRecordLaw G ξ).map (frestrictLe t) {a}).toReal =
      colourWordProbability ξ (actualTransitionMatrix G) G.root
        (initialWordFirst a) (initialWordTail t a) := by
  rw [← initialWordEndMass_sum]
  simp_rw [initialWordEndMass_eq_matrix]
  simp [colourWordProbability, Matrix.mulVec_apply_eq_sum]

/-- Equality of the matrix expressions for all finite words implies equality
of the actual conditional laws of the infinite record. -/
theorem fixedColourRecordLaw_eq_of_word_matrix_eq
    {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C]
    [MeasurableSingletonClass C] (G H : RootedGraph n) (ξ η : Fin n → C)
    (h : ∀ (a : C) (as : List C),
      colourWordProbability ξ (actualTransitionMatrix G) G.root a as =
        colourWordProbability η (actualTransitionMatrix H) H.root a as) :
    fixedColourRecordLaw G ξ = fixedColourRecordLaw H η := by
  apply measure_eq_of_prefix_singletons
  intro t a
  rw [← Measure.map_apply (measurable_frestrictLe t) (measurableSet_singleton a),
    ← Measure.map_apply (measurable_frestrictLe t) (measurableSet_singleton a)]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [fixedColourRecordLaw_prefix_toReal_eq_matrix,
    fixedColourRecordLaw_prefix_toReal_eq_matrix,h]

end GraphReconstruction
