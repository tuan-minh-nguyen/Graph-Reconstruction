module

public import GraphReconstruction.Switching
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# The incidence of the four switched vertices

In Section 3.1 the six right vertices correspond to the six edges of the
complete graph on four vertices. We give this incidence explicitly and
derive the finite colour-word comparison using the existing switching theorem.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace GraphReconstruction

/-- The plus incidence: the rows are the four types and the columns are
12, 13, 14, 23, 24, 34 in this order. -/
def plusIncidenceNat (i : Fin 4) (j : Fin 6) : ℕ :=
  if (i = 0 ∧ (j = 0 ∨ j = 1 ∨ j = 2)) ∨
     (i = 1 ∧ (j = 0 ∨ j = 3 ∨ j = 4)) ∨
     (i = 2 ∧ (j = 1 ∨ j = 3 ∨ j = 5)) ∨
     (i = 3 ∧ (j = 2 ∨ j = 4 ∨ j = 5)) then 1 else 0

theorem plusIncidenceNat_row_sum (i : Fin 4) :
    ∑ j : Fin 6, plusIncidenceNat i j = 3 := by
  revert i
  decide

theorem plusIncidenceNat_col_sum (j : Fin 6) :
    ∑ i : Fin 4, plusIncidenceNat i j = 2 := by
  revert j
  decide

theorem plusIncidenceNat_le_one (i : Fin 4) (j : Fin 6) :
    plusIncidenceNat i j ≤ 1 := by
  unfold plusIncidenceNat
  split <;> omega

/-- The six right vertices, with any additional left vertices indexed by W.
No switched vertex is adjacent to a vertex of W. -/
def plusIncidence (W : Type*) : Matrix (Fin 4) (Fin 6 ⊕ W) ℝ :=
  Matrix.of fun i j => match j with
    | Sum.inl j => plusIncidenceNat i j
    | Sum.inr _ => 0

theorem plusIncidence_row_sum (W : Type*) [Fintype W] (i : Fin 4) :
    ∑ j : Fin 6 ⊕ W, plusIncidence W i j = 3 := by
  rw [Fintype.sum_sum_type]
  change (∑ j : Fin 6, (plusIncidenceNat i j : ℝ)) + (∑ _j : W, (0 : ℝ)) = 3
  rw [Finset.sum_const_zero, add_zero, ← Nat.cast_sum, plusIncidenceNat_row_sum]
  norm_num

theorem plusIncidence_col_sum (W : Type*) (j : Fin 6 ⊕ W) :
    (∀ i, plusIncidence W i j = 0) ∨ ∑ i : Fin 4, plusIncidence W i j = 2 := by
  cases j with
  | inl j =>
    right
    change ∑ i : Fin 4, (plusIncidenceNat i j : ℝ) = 2
    rw [← Nat.cast_sum, plusIncidenceNat_col_sum]
    norm_num
  | inr j => exact Or.inl (fun _ => rfl)

/-- For this explicit incidence, switching a monochromatic plus set preserves
the probability of each initial word from any vertex outside the set. The
matrix A₀ is the unchanged adjacency on the other vertices. -/
theorem colourWordProbability_eq_of_explicit_plus_switch
    {W C : Type*} [Fintype W] [DecidableEq W] [DecidableEq C]
    (ξ : Fin 4 ⊕ (Fin 6 ⊕ W) → C) (c : C)
    (hξ : ∀ i : Fin 4, ξ (Sum.inl i) = c)
    (A₀ : Matrix (Fin 6 ⊕ W) (Fin 6 ⊕ W) ℝ)
    (root : Fin 6 ⊕ W) (a : C) (as : List C) :
    colourWordProbability ξ
      (rowNormalizedAdjacency (Matrix.fromBlocks 0
        (switchedIncidence (plusIncidence W)) (switchedIncidence (plusIncidence W))ᵀ A₀))
      (Sum.inr root) a as =
    colourWordProbability ξ
      (rowNormalizedAdjacency (Matrix.fromBlocks 0 (plusIncidence W) (plusIncidence W)ᵀ A₀))
      (Sum.inr root) a as := by
  exact colourWordProbability_eq_of_monochromaticSwitch ξ c hξ
    (plusIncidence W) A₀ (plusIncidence_col_sum W) 3
    (plusIncidence_row_sum W) root a as


section ExplicitFamily

/-- The plus and minus vertices of type i in the graph G_t of Section 3.1. -/
abbrev FamilyLeft (k : Fin 4 → ℕ) (t : ℕ) :=
  (Σ i : Fin 4, Fin (k i - t)) ⊕ (Fin 4 × Fin t)

/-- The six right vertices followed by all the left vertices of G_t. -/
abbrev FamilyVertex (k : Fin 4 → ℕ) (t : ℕ) :=
  Fin 6 ⊕ FamilyLeft k t

/-- A plus vertex is adjacent to the three right vertices of its type;
a minus vertex is adjacent to the complementary three right vertices. -/
def familyIncidence {k : Fin 4 → ℕ} {t : ℕ}
    (x : FamilyLeft k t) (j : Fin 6) : Prop :=
  match x with
  | Sum.inl p => plusIncidenceNat p.1 j = 1
  | Sum.inr p => plusIncidenceNat p.1 j = 0

/-- The explicit bipartite graph family in Section 3.1, before transport
to a vertex set of the form Fin n. -/
def lowerBoundGraph (k : Fin 4 → ℕ) (t : ℕ) : SimpleGraph (FamilyVertex k t) where
  Adj u v := match u, v with
    | Sum.inl j, Sum.inr x => familyIncidence x j
    | Sum.inr x, Sum.inl j => familyIncidence x j
    | _, _ => False
  symm := ⟨by
    intro u v
    cases u <;> cases v <;> exact id⟩
  loopless := ⟨by
    intro u
    cases u <;> exact id⟩

/-- Each plus type shares a right neighbour with plus type 0. -/
theorem plus_types_share_right : ∀ i : Fin 4, ∃ j : Fin 6,
    plusIncidenceNat 0 j = 1 ∧ plusIncidenceNat i j = 1 := by
  decide

/-- Every right vertex has a plus neighbour whenever every plus type is present. -/
theorem right_has_plus_type : ∀ j : Fin 6, ∃ i : Fin 4,
    plusIncidenceNat i j = 1 := by
  decide

/-- Every minus type has a right neighbour. -/
theorem minus_type_has_right : ∀ i : Fin 4, ∃ j : Fin 6,
    plusIncidenceNat i j = 0 := by
  decide

/-- The explicit family is connected when each plus type has a vertex.
There is no positivity requirement on the number of minus vertices. -/
theorem lowerBoundGraph_connected (k : Fin 4 → ℕ) (t : ℕ)
    (hplus : ∀ i, 0 < k i - t) : (lowerBoundGraph k t).Connected := by
  let p : Fin 4 → FamilyVertex k t :=
    fun i => Sum.inr (Sum.inl ⟨i, ⟨0, hplus i⟩⟩)
  let G := lowerBoundGraph k t
  have plusReach (i : Fin 4) (v : Fin (k i - t)) :
      G.Reachable (p 0) (Sum.inr (Sum.inl ⟨i, v⟩)) := by
    obtain ⟨j, h0, hi⟩ := plus_types_share_right i
    have h₁ : G.Adj (p 0) (Sum.inl j) := h0
    have h₂ : G.Adj (Sum.inl j) (Sum.inr (Sum.inl ⟨i, v⟩)) := hi
    exact h₁.reachable.trans h₂.reachable
  have rightReach (j : Fin 6) : G.Reachable (p 0) (Sum.inl j) := by
    obtain ⟨i, hi⟩ := right_has_plus_type j
    have ha : G.Adj (p i) (Sum.inl j) := hi
    exact (plusReach i ⟨0, hplus i⟩).trans ha.reachable
  apply (SimpleGraph.connected_iff_exists_forall_reachable G).mpr
  refine ⟨p 0, ?_⟩
  intro v
  rcases v with j | (x | x)
  · exact rightReach j
  · exact plusReach x.1 x.2
  · obtain ⟨j, hj⟩ := minus_type_has_right x.1
    have ha : G.Adj (Sum.inl j) (Sum.inr (Sum.inr x)) := hj
    exact (rightReach j).trans ha.reachable


/-- The family has n vertices when the sum of the four type sizes is n-6,
independently of the switching parameter. -/
theorem lowerBoundGraph_card (k : Fin 4 → ℕ) (t : ℕ)
    (h : ∀ i, t ≤ k i) :
    Fintype.card (FamilyVertex k t) = 6 + ∑ i, k i := by
  classical
  simp only [FamilyVertex, FamilyLeft, Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_fin, Fintype.card_prod]
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  omega

/-- The number of neighbours of any vertex, expressed as a finite sum of
adjacency indicators. -/
noncomputable def familyDegree (k : Fin 4 → ℕ) (t : ℕ) (v : FamilyVertex k t) : ℕ := by
  classical
  exact ∑ w : FamilyVertex k t, if (lowerBoundGraph k t).Adj v w then 1 else 0

private theorem plusIncidenceNat_eq_one_iff (i : Fin 4) (j : Fin 6) :
    (if plusIncidenceNat i j = 1 then (1 : ℕ) else 0) = plusIncidenceNat i j := by
  have h := plusIncidenceNat_le_one i j
  split_ifs <;> omega

private theorem plusIncidenceNat_eq_zero_iff (i : Fin 4) (j : Fin 6) :
    (if plusIncidenceNat i j = 0 then (1 : ℕ) else 0) = 1 - plusIncidenceNat i j := by
  have h := plusIncidenceNat_le_one i j
  split_ifs <;> omega

theorem minusIncidenceNat_row_sum (i : Fin 4) :
    ∑ j : Fin 6, (1 - plusIncidenceNat i j) = 3 := by
  revert i
  decide

theorem minusIncidenceNat_col_sum (j : Fin 6) :
    ∑ i : Fin 4, (1 - plusIncidenceNat i j) = 2 := by
  revert j
  decide

/-- Every left vertex has degree three. -/
theorem familyDegree_left (k : Fin 4 → ℕ) (t : ℕ) (x : FamilyLeft k t) :
    familyDegree k t (Sum.inr x) = 3 := by
  classical
  unfold familyDegree
  rw [Fintype.sum_sum_type]
  have hzero : (∑ y : FamilyLeft k t,
      if (lowerBoundGraph k t).Adj (Sum.inr x) (Sum.inr y) then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro y _
    exact if_neg (by exact id)
  rw [hzero, add_zero]
  cases x with
  | inl p =>
    calc
      _ = ∑ j : Fin 6, plusIncidenceNat p.1 j := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : plusIncidenceNat p.1 j = 1
        · have hAdj : (lowerBoundGraph k t).Adj
              (Sum.inr (Sum.inl p)) (Sum.inl j) := hj
          rw [if_pos hAdj]
          exact hj.symm
        · have hAdj : ¬(lowerBoundGraph k t).Adj
              (Sum.inr (Sum.inl p)) (Sum.inl j) := hj
          rw [if_neg hAdj]
          have hle := plusIncidenceNat_le_one p.1 j
          omega
      _ = 3 := plusIncidenceNat_row_sum p.1
  | inr p =>
    calc
      _ = ∑ j : Fin 6, (1 - plusIncidenceNat p.1 j) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : plusIncidenceNat p.1 j = 0
        · have hAdj : (lowerBoundGraph k t).Adj
              (Sum.inr (Sum.inr p)) (Sum.inl j) := hj
          rw [if_pos hAdj, hj]
        · have hAdj : ¬(lowerBoundGraph k t).Adj
              (Sum.inr (Sum.inr p)) (Sum.inl j) := hj
          rw [if_neg hAdj]
          have hle := plusIncidenceNat_le_one p.1 j
          have hjone : plusIncidenceNat p.1 j = 1 := by omega
          rw [hjone]
      _ = 3 := minusIncidenceNat_row_sum p.1

/-- Each right vertex has degree equal to the sum of the corresponding two
type sizes, independent of t. We express the two types by their plus incidences. -/
theorem familyDegree_right (k : Fin 4 → ℕ) (t : ℕ) (j : Fin 6)
    (h : ∀ i, t ≤ k i) :
    familyDegree k t (Sum.inl j) = ∑ i : Fin 4, k i * plusIncidenceNat i j := by
  classical
  unfold familyDegree
  rw [Fintype.sum_sum_type]
  have hzero : (∑ j' : Fin 6,
      if (lowerBoundGraph k t).Adj (Sum.inl j) (Sum.inl j') then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j' _
    exact if_neg (by exact id)
  rw [hzero, zero_add, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type]
  have hplus (i : Fin 4) (v : Fin (k i - t)) :
      (if (lowerBoundGraph k t).Adj (Sum.inl j) (Sum.inr (Sum.inl ⟨i, v⟩))
        then 1 else 0) = plusIncidenceNat i j := by
    by_cases hj : plusIncidenceNat i j = 1
    · have hAdj : (lowerBoundGraph k t).Adj (Sum.inl j) (Sum.inr (Sum.inl ⟨i, v⟩)) := hj
      rw [if_pos hAdj]
      exact hj.symm
    · have hAdj : ¬(lowerBoundGraph k t).Adj (Sum.inl j) (Sum.inr (Sum.inl ⟨i, v⟩)) := hj
      rw [if_neg hAdj]
      have hle := plusIncidenceNat_le_one i j
      omega
  have hminus (i : Fin 4) (v : Fin t) :
      (if (lowerBoundGraph k t).Adj (Sum.inl j) (Sum.inr (Sum.inr (i, v)))
        then 1 else 0) = 1 - plusIncidenceNat i j := by
    by_cases hj : plusIncidenceNat i j = 0
    · have hAdj : (lowerBoundGraph k t).Adj (Sum.inl j) (Sum.inr (Sum.inr (i, v))) := hj
      rw [if_pos hAdj, hj]
    · have hAdj : ¬(lowerBoundGraph k t).Adj (Sum.inl j) (Sum.inr (Sum.inr (i, v))) := hj
      rw [if_neg hAdj]
      have hle := plusIncidenceNat_le_one i j
      have hjone : plusIncidenceNat i j = 1 := by omega
      rw [hjone]
  simp_rw [hplus, hminus]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (∑ i : Fin 4, (k i - t) * plusIncidenceNat i j) +
    (∑ i : Fin 4, t * (1 - plusIncidenceNat i j)) = _
  have hsum : ∑ i : Fin 4, t * (1 - plusIncidenceNat i j) =
      ∑ i : Fin 4, t * plusIncidenceNat i j := by
    simp only [← Finset.mul_sum, minusIncidenceNat_col_sum, plusIncidenceNat_col_sum]
  rw [hsum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_mul, Nat.sub_add_cancel (h i)]

/-- All six right degrees exceed three when every type size is at least two. -/
theorem familyDegree_right_gt_three (k : Fin 4 → ℕ) (t : ℕ) (j : Fin 6)
    (h : ∀ i, t ≤ k i) (hk : ∀ i, 2 ≤ k i) :
    3 < familyDegree k t (Sum.inl j) := by
  rw [familyDegree_right k t j h]
  have hb : ∑ i : Fin 4, 2 * plusIncidenceNat i j ≤
      ∑ i : Fin 4, k i * plusIncidenceNat i j := by
    exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (hk i))
  rw [← Finset.mul_sum, plusIncidenceNat_col_sum] at hb
  omega


/-- The plus or minus type of a left vertex. -/
def familyLeftType {k : Fin 4 → ℕ} {t : ℕ}
    (x : FamilyLeft k t) : Fin 4 ⊕ Fin 4 :=
  match x with
  | Sum.inl p => Sum.inl p.1
  | Sum.inr p => Sum.inr p.1

private def typeIncidence (i : Fin 4 ⊕ Fin 4) (j : Fin 6) : Prop :=
  match i with
  | Sum.inl i => plusIncidenceNat i j = 1
  | Sum.inr i => plusIncidenceNat i j = 0

private instance (i : Fin 4 ⊕ Fin 4) (j : Fin 6) :
    Decidable (typeIncidence i j) := by
  cases i <;> unfold typeIncidence <;> infer_instance

private theorem typeIncidence_injective :
    ∀ a b : Fin 4 ⊕ Fin 4,
      (∀ j : Fin 6, typeIncidence a j ↔ typeIncidence b j) → a = b := by
  decide

private theorem familyIncidence_type {k : Fin 4 → ℕ} {t : ℕ}
    (x : FamilyLeft k t) (j : Fin 6) :
    familyIncidence x j ↔ typeIncidence (familyLeftType x) j := by
  cases x <;> rfl

/-- Two left vertices have identical open neighbourhoods precisely when they
have the same type, including their plus or minus sign. -/
theorem familyLeft_same_neighbours_iff {k : Fin 4 → ℕ} {t : ℕ}
    (x y : FamilyLeft k t) :
    (∀ z : FamilyVertex k t,
      (lowerBoundGraph k t).Adj (Sum.inr x) z ↔
        (lowerBoundGraph k t).Adj (Sum.inr y) z) ↔
      familyLeftType x = familyLeftType y := by
  constructor
  · intro h
    apply typeIncidence_injective
    intro j
    rw [← familyIncidence_type x j, ← familyIncidence_type y j]
    exact h (Sum.inl j)
  · intro h z
    cases z with
    | inl j =>
      change familyIncidence x j ↔ familyIncidence y j
      rw [familyIncidence_type, familyIncidence_type, h]
    | inr z => rfl

private theorem familyLeft_has_right {k : Fin 4 → ℕ} {t : ℕ}
    (x : FamilyLeft k t) : ∃ j : Fin 6, familyIncidence x j := by
  cases x with
  | inl p =>
    obtain ⟨j, _, hj⟩ := plus_types_share_right p.1
    exact ⟨j, hj⟩
  | inr p => exact minus_type_has_right p.1

/-- The set of vertices with the same open neighbourhood as v, including v. -/
def SameNeighbourClass {V : Type*} (G : SimpleGraph V) (v : V) :=
  {w : V // ∀ z : V, G.Adj v z ↔ G.Adj w z}

/-- The cardinality of a class of identical neighbourhoods is an isomorphism
invariant. -/
theorem sameNeighbourClass_card_iso {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    Nat.card (SameNeighbourClass G v) = Nat.card (SameNeighbourClass H (e v)) := by
  let f : SameNeighbourClass G v → SameNeighbourClass H (e v) :=
    fun x => ⟨e x.val, by
      intro z
      obtain ⟨u, rfl⟩ := e.surjective z
      simpa only [e.map_adj_iff] using x.property u⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      apply Subtype.ext
      exact e.injective (congrArg Subtype.val h)
    · intro y
      obtain ⟨w, hw⟩ := e.surjective y.val
      have hw' : ∀ z : V, G.Adj v z ↔ G.Adj w z := by
        intro z
        simpa only [← hw, e.map_adj_iff] using y.property (e z)
      exact ⟨⟨w, hw'⟩, Subtype.ext hw⟩
  exact Nat.card_congr (Equiv.ofBijective f hf)

private def familyVertexIndex {k : Fin 4 → ℕ} {t : ℕ}
    (v : FamilyVertex k t) : ℕ :=
  match v with
  | Sum.inl j => j.val
  | Sum.inr (Sum.inl p) => p.2.val
  | Sum.inr (Sum.inr p) => p.2.val

/-- The number of vertices sharing the neighbourhood of a plus vertex of
type i is exactly k i - t. -/
theorem sameNeighbourClass_plus_card (k : Fin 4 → ℕ) (t : ℕ)
    (i : Fin 4) (v : Fin (k i - t)) :
    Nat.card (SameNeighbourClass (lowerBoundGraph k t)
      (Sum.inr (Sum.inl ⟨i, v⟩))) = k i - t := by
  let x : FamilyLeft k t := Sum.inl ⟨i, v⟩
  let G := lowerBoundGraph k t
  let f : Fin (k i - t) → SameNeighbourClass G (Sum.inr x) :=
    fun w => ⟨Sum.inr (Sum.inl ⟨i, w⟩),
      (familyLeft_same_neighbours_iff x (Sum.inl ⟨i, w⟩)).mpr rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      apply Fin.ext
      exact congrArg (fun y : SameNeighbourClass G (Sum.inr x) =>
        familyVertexIndex y.val) h
    · rintro ⟨y, hy⟩
      cases y with
      | inl j =>
        obtain ⟨z, hz⟩ := familyLeft_has_right x
        have hn := (hy (Sum.inl z)).mp hz
        change False at hn
        exact hn.elim
      | inr y =>
        have ht := (familyLeft_same_neighbours_iff x y).mp hy
        cases y with
        | inl p =>
          rcases p with ⟨i', w⟩
          have he : i = i' := Sum.inl.inj ht
          subst i'
          exact ⟨w, Subtype.ext rfl⟩
        | inr p =>
          change Sum.inl i = Sum.inr p.1 at ht
          cases ht
  have h := Nat.card_congr (Equiv.ofBijective f hf)
  simpa [x, G] using h.symm

/-- The number of vertices sharing the neighbourhood of a minus vertex is t. -/
theorem sameNeighbourClass_minus_card (k : Fin 4 → ℕ) (t : ℕ)
    (i : Fin 4) (v : Fin t) :
    Nat.card (SameNeighbourClass (lowerBoundGraph k t)
      (Sum.inr (Sum.inr (i, v)))) = t := by
  let x : FamilyLeft k t := Sum.inr (i, v)
  let G := lowerBoundGraph k t
  let f : Fin t → SameNeighbourClass G (Sum.inr x) :=
    fun w => ⟨Sum.inr (Sum.inr (i, w)),
      (familyLeft_same_neighbours_iff x (Sum.inr (i, w))).mpr rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      apply Fin.ext
      exact congrArg (fun y : SameNeighbourClass G (Sum.inr x) =>
        familyVertexIndex y.val) h
    · rintro ⟨y, hy⟩
      cases y with
      | inl j =>
        obtain ⟨z, hz⟩ := familyLeft_has_right x
        have hn := (hy (Sum.inl z)).mp hz
        change False at hn
        exact hn.elim
      | inr y =>
        have ht := (familyLeft_same_neighbours_iff x y).mp hy
        cases y with
        | inl p =>
          change Sum.inr i = Sum.inl p.1 at ht
          cases ht
        | inr p =>
          rcases p with ⟨i', w⟩
          have he : i = i' := Sum.inr.inj ht
          subst i'
          exact ⟨w, Subtype.ext rfl⟩
  have h := Nat.card_congr (Equiv.ofBijective f hf)
  simpa [x, G] using h.symm

/-- Isomorphisms preserve the degree computed by the sum of adjacency
indicators. -/
theorem familyDegree_iso {k l : Fin 4 → ℕ} {t s : ℕ}
    (e : lowerBoundGraph k t ≃g lowerBoundGraph l s)
    (v : FamilyVertex k t) :
    familyDegree l s (e v) = familyDegree k t v := by
  classical
  symm
  unfold familyDegree
  apply Fintype.sum_equiv e.toEquiv
  intro x
  change (if (lowerBoundGraph k t).Adj v x then 1 else 0) =
    (if (lowerBoundGraph l s).Adj (e v) (e x) then 1 else 0)
  simp only [e.map_adj_iff]

/-- Pairwise nonisomorphism of the manuscript's graph family. For consecutive
or nonconsecutive switching parameters in the prescribed interval, the largest
number of degree-three vertices having identical neighbourhoods strictly
decreases as the parameter increases. -/
theorem lowerBoundGraph_nonisomorphic_of_lt (k : Fin 4 → ℕ) (t s : ℕ)
    (hts : t < s) (hk : ∀ i, 2 ≤ k i)
    (hs : ∀ i, s < k i - s) :
    ¬ Nonempty (lowerBoundGraph k t ≃g lowerBoundGraph k s) := by
  classical
  rintro ⟨e⟩
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin 4)) k Finset.univ_nonempty
  have hi : 0 < k i - t := by
    have := hs i
    omega
  let v : Fin (k i - t) := ⟨0, hi⟩
  let x : FamilyVertex k t := Sum.inr (Sum.inl ⟨i, v⟩)
  have hdeg : familyDegree k s (e x) = 3 :=
    (familyDegree_iso e x).trans (familyDegree_left k t _)
  have hclass := sameNeighbourClass_card_iso e x
  change Nat.card (SameNeighbourClass (lowerBoundGraph k t)
    (Sum.inr (Sum.inl ⟨i, v⟩))) =
      Nat.card (SameNeighbourClass (lowerBoundGraph k s) (e x)) at hclass
  rw [sameNeighbourClass_plus_card] at hclass
  have hsle (j : Fin 4) : s ≤ k j := by
    have := hs j
    omega
  cases hx : e x with
  | inl j =>
    have hgt := familyDegree_right_gt_three k s j hsle hk
    rw [hx] at hdeg
    omega
  | inr y =>
    cases y with
    | inl p =>
      rcases p with ⟨j, w⟩
      rw [hx, sameNeighbourClass_plus_card] at hclass
      have hj := hmax j (Finset.mem_univ j)
      have hsj := hs j
      omega
    | inr p =>
      rcases p with ⟨j, w⟩
      rw [hx, sameNeighbourClass_minus_card] at hclass
      have hsi := hs i
      omega

end ExplicitFamily

end GraphReconstruction
