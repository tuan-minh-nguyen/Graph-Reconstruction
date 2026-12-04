module

public import GraphReconstruction.WordLaw
public import GraphReconstruction.LowerBoundFamily
public import GraphReconstruction.LowerBoundRisk
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Switching consecutive members of the lower-bound family

For each choice of one plus vertex of each type and one minus vertex
of each type in the next graph, we write both graphs on the same finite
vertex set. On the four selected vertices the incidence is complemented;
all other edges agree. The right vertices, including the root, are fixed.

The proof of the colour-record comparison then applies the previously
developed matrix identity to the actual infinite record law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ENNReal

namespace GraphReconstruction

section Relabelling

variable {n : ℕ} [Nontrivial (Fin n)]

/-- The adjacency matrix of a finite simple graph. -/
noncomputable def graphAdjacencyArray {V : Type*} (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.of fun v w => @ite ℝ (G.Adj v w) (Classical.propDecidable _) 1 0

/-- The matrix of actual transition probabilities after relabelling the
vertices is the row-normalized adjacency matrix of the relabelled graph. -/
theorem actualTransitionMatrix_relabel {V : Type*} [Fintype V] [DecidableEq V]
    (G : RootedGraph n) (e : V ≃ Fin n) :
    Matrix.of (fun v w => actualTransitionMatrix G (e v) (e w)) =
      rowNormalizedAdjacency (graphAdjacencyArray (G.graph.val.comap e)) := by
  classical
  ext v w
  have hsum : (∑ z : V, graphAdjacencyArray (G.graph.val.comap e) v z) =
      ((walkNeighbours G (e v)).card : ℝ) := by
    calc
      _ = ∑ z : Fin n, (if G.graph.val.Adj (e v) z then (1 : ℝ) else 0) := by
        apply Fintype.sum_equiv e
        intro z
        rfl
      _ = _ := by
        rw [← Finset.sum_filter]
        simp [walkNeighbours, nsmul_eq_mul]
  rw [Matrix.of_apply, rowNormalizedAdjacency_apply, hsum]
  change (walkStepMeasure G (e v) {e w}).toReal =
    (if G.graph.val.Adj (e v) (e w) then 1 else 0) / ((walkNeighbours G (e v)).card : ℝ)
  rw [walkStepMeasure_singleton]
  by_cases h : G.graph.val.Adj (e v) (e w)
  · simp [h, one_div]
  · simp [h]

/-- Relabelling all the vertices leaves the word expression unchanged. -/
theorem colourWordProbability_relabel
    {V W C : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [DecidableEq C] (e : V ≃ W) (ξ : W → C) (P : Matrix W W ℝ)
    (v : V) (a : C) (as : List C) :
    colourWordProbability (ξ ∘ e) (Matrix.of fun x y => P (e x) (e y)) v a as =
      colourWordProbability ξ P (e v) a as := by
  induction as generalizing v a with
  | nil => simp
  | cons b as ih =>
    rw [colourWordProbability_cons, colourWordProbability_cons]
    simp_rw [ih]
    congr 1
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- A monochromatic switch gives equality of the two actual record laws,
when the two graphs have the prescribed incidence blocks after relabelling.
No equality of record laws is assumed. -/
theorem fixedColourRecordLaw_eq_of_relabelledSwitch
    {W C : Type*} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    (G H : RootedGraph n) (e f : Fin 4 ⊕ W ≃ Fin n)
    (ξ η : Fin n → C) (hcol : ξ ∘ e = η ∘ f)
    (c : C) (hmono : ∀ i : Fin 4, ξ (e (Sum.inl i)) = c)
    (M : Matrix (Fin 4) W ℝ) (A₀ : Matrix W W ℝ)
    (hM : ∀ j, (∀ i, M i j = 0) ∨ ∑ i, M i j = 2)
    (d : ℝ) (hd : ∀ i : Fin 4, ∑ j, M i j = d)
    (r : W) (hGroot : e (Sum.inr r) = G.root) (hHroot : f (Sum.inr r) = H.root)
    (hG : graphAdjacencyArray (G.graph.val.comap e) = Matrix.fromBlocks 0 M Mᵀ A₀)
    (hH : graphAdjacencyArray (H.graph.val.comap f) =
      Matrix.fromBlocks 0 (switchedIncidence M) (switchedIncidence M)ᵀ A₀) :
    fixedColourRecordLaw G ξ = fixedColourRecordLaw H η := by
  apply fixedColourRecordLaw_eq_of_word_matrix_eq
  intro a as
  rw [← hGroot, ← hHroot, ← colourWordProbability_relabel e,
    ← colourWordProbability_relabel f, actualTransitionMatrix_relabel,
    actualTransitionMatrix_relabel, hG, hH, ← hcol]
  exact (colourWordProbability_eq_of_monochromaticSwitch (ξ ∘ e) c hmono
    M A₀ hM d hd r a as).symm

end Relabelling

section Family

/-- Splitting a finite set into a prescribed point and all the remaining
points, retaining their natural order. -/
noncomputable def finPointSplit {q : ℕ} (p : Fin (q+1)) :
    Unit ⊕ Fin q ≃ Fin (q+1) := by
  let f : Unit ⊕ Fin q → Fin (q+1) := Sum.elim (fun _ => p) p.succAbove
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => cases a; cases b; rfl
      | inr b => exact (Fin.succAbove_ne p b h.symm).elim
    | inr a =>
      cases b with
      | inl b => exact (Fin.succAbove_ne p a h).elim
      | inr b => exact congrArg Sum.inr ((Fin.succAbove_right_injective (p := p)) h)
  · intro a
    by_cases h : a = p
    · exact ⟨Sum.inl (),h.symm⟩
    · obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq h
      exact ⟨Sum.inr b,hb⟩

def sigmaUnitEquiv (I : Type*) : I ≃ (Σ _ : I, Unit) where
  toFun i := ⟨i,()⟩
  invFun i := i.1
  left_inv _ := rfl
  right_inv i := by rcases i with ⟨i,⟨⟩⟩; rfl

/-- The vertices outside the selected four vertices, common to both
representations of consecutive graphs. -/
abbrev FamilyRest (k : Fin 4 → ℕ) (t : ℕ) :=
  Fin 6 ⊕ ((Σ i : Fin 4, Fin (k i - (t+1))) ⊕ (Fin 4 × Fin t))

def plusRearrange (P M : Type*) :
    Fin 4 ⊕ (Fin 6 ⊕ (P ⊕ M)) ≃ Fin 6 ⊕ ((Fin 4 ⊕ P) ⊕ M) where
  toFun
    | Sum.inl i => Sum.inr (Sum.inl (Sum.inl i))
    | Sum.inr (Sum.inl j) => Sum.inl j
    | Sum.inr (Sum.inr (Sum.inl p)) => Sum.inr (Sum.inl (Sum.inr p))
    | Sum.inr (Sum.inr (Sum.inr m)) => Sum.inr (Sum.inr m)
  invFun
    | Sum.inl j => Sum.inr (Sum.inl j)
    | Sum.inr (Sum.inl (Sum.inl i)) => Sum.inl i
    | Sum.inr (Sum.inl (Sum.inr p)) => Sum.inr (Sum.inr (Sum.inl p))
    | Sum.inr (Sum.inr m) => Sum.inr (Sum.inr (Sum.inr m))
  left_inv := by rintro (i | (j | (p | m))) <;> rfl
  right_inv := by rintro (j | ((i | p) | m)) <;> rfl

def minusRearrange (P M : Type*) :
    Fin 4 ⊕ (Fin 6 ⊕ (P ⊕ M)) ≃ Fin 6 ⊕ (P ⊕ (Fin 4 ⊕ M)) where
  toFun
    | Sum.inl i => Sum.inr (Sum.inr (Sum.inl i))
    | Sum.inr (Sum.inl j) => Sum.inl j
    | Sum.inr (Sum.inr (Sum.inl p)) => Sum.inr (Sum.inl p)
    | Sum.inr (Sum.inr (Sum.inr m)) => Sum.inr (Sum.inr (Sum.inr m))
  invFun
    | Sum.inl j => Sum.inr (Sum.inl j)
    | Sum.inr (Sum.inl p) => Sum.inr (Sum.inr (Sum.inl p))
    | Sum.inr (Sum.inr (Sum.inl i)) => Sum.inl i
    | Sum.inr (Sum.inr (Sum.inr m)) => Sum.inr (Sum.inr (Sum.inr m))
  left_inv := by rintro (i | (j | (p | m))) <;> rfl
  right_inv := by rintro (j | (p | (i | m))) <;> rfl

theorem plusSize_succ {k t : ℕ} (h : t+1 ≤ k) :
    k - (t+1) + 1 = k-t := by omega

noncomputable def splitPlusTypes (k : Fin 4 → ℕ) (t : ℕ)
    (h : ∀ i, t+1 ≤ k i) (s : FourSelection (fun i => k i-t)) :
    Fin 4 ⊕ (Σ i : Fin 4, Fin (k i-(t+1))) ≃ (Σ i : Fin 4, Fin (k i-t)) :=
  (Equiv.sumCongr (sigmaUnitEquiv (Fin 4)) (Equiv.refl _)).trans
    ((Equiv.sigmaSumDistrib (fun _ : Fin 4 => Unit) (fun i => Fin (k i-(t+1)))).symm.trans
      (Equiv.sigmaCongrRight fun i =>
        (finPointSplit (Fin.cast (plusSize_succ (h i)).symm (s i))).trans
          (finCongr (plusSize_succ (h i)))))

noncomputable def splitMinusTypes (t : ℕ)
    (s : FourSelection (fun _ => t+1)) :
    Fin 4 ⊕ (Fin 4 × Fin t) ≃ (Fin 4 × Fin (t+1)) :=
  (Equiv.sumCongr (sigmaUnitEquiv (Fin 4)) (Equiv.sigmaEquivProd (Fin 4) (Fin t)).symm).trans
    ((Equiv.sigmaSumDistrib (fun _ : Fin 4 => Unit) (fun _ => Fin t)).symm.trans
      ((Equiv.sigmaCongrRight fun i => finPointSplit (s i)).trans
        (Equiv.sigmaEquivProd (Fin 4) (Fin (t+1)))))

/-- The chosen plus vertices in G_t appear first, in type order. -/
noncomputable def plusSplitEquiv (k : Fin 4 → ℕ) (t : ℕ)
    (h : ∀ i, t+1 ≤ k i) (s : FourSelection (fun i => k i-t)) :
    Fin 4 ⊕ FamilyRest k t ≃ FamilyVertex k t :=
  (plusRearrange _ _).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (splitPlusTypes k t h s) (Equiv.refl _)))

/-- The chosen minus vertices in G_(t+1) appear first, in type order. -/
noncomputable def minusSplitEquiv (k : Fin 4 → ℕ) (t : ℕ)
    (s : FourSelection (fun _ => t+1)) :
    Fin 4 ⊕ FamilyRest k t ≃ FamilyVertex k (t+1) :=
  (minusRearrange _ _).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) (splitMinusTypes t s)))

@[simp] theorem plusSplitEquiv_selected (k : Fin 4 → ℕ) (t : ℕ)
    (h : ∀ i, t+1 ≤ k i) (s : FourSelection (fun i => k i-t)) (i : Fin 4) :
    plusSplitEquiv k t h s (Sum.inl i) = Sum.inr (Sum.inl ⟨i,s i⟩) := by
  change Sum.inr (Sum.inl (⟨i,Fin.cast (plusSize_succ (h i))
    (Fin.cast (plusSize_succ (h i)).symm (s i))⟩ : Σ i : Fin 4, Fin (k i-t))) = _
  have he : Fin.cast (plusSize_succ (h i))
      (Fin.cast (plusSize_succ (h i)).symm (s i)) = s i := Fin.ext rfl
  rw [he]

@[simp] theorem minusSplitEquiv_selected (k : Fin 4 → ℕ) (t : ℕ)
    (s : FourSelection (fun _ => t+1)) (i : Fin 4) :
    minusSplitEquiv k t s (Sum.inl i) = Sum.inr (Sum.inr (i,s i)) := rfl

@[simp] theorem plusSplitEquiv_right (k : Fin 4 → ℕ) (t : ℕ)
    (h : ∀ i, t+1 ≤ k i) (s : FourSelection (fun i => k i-t)) (j : Fin 6) :
    plusSplitEquiv k t h s (Sum.inr (Sum.inl j)) = Sum.inl j := rfl

@[simp] theorem minusSplitEquiv_right (k : Fin 4 → ℕ) (t : ℕ)
    (s : FourSelection (fun _ => t+1)) (j : Fin 6) :
    minusSplitEquiv k t s (Sum.inr (Sum.inl j)) = Sum.inl j := rfl

/-- All other vertices retain their type and sign. In particular the
adjacency on the complement of the selected set is unchanged. -/
theorem familySplit_complement_adj (k : Fin 4 → ℕ) (t : ℕ)
    (h : ∀ i, t+1 ≤ k i) (s : FourSelection (fun i => k i-t))
    (s' : FourSelection (fun _ => t+1)) (u v : FamilyRest k t) :
    (lowerBoundGraph k t).Adj
      (plusSplitEquiv k t h s (Sum.inr u)) (plusSplitEquiv k t h s (Sum.inr v)) ↔
    (lowerBoundGraph k (t+1)).Adj
      (minusSplitEquiv k t s' (Sum.inr u)) (minusSplitEquiv k t s' (Sum.inr v)) := by
  rcases u with (u | (u | u)) <;> rcases v with (v | (v | v)) <;> rfl

private theorem plusIncidence_cast_indicator (i : Fin 4) (j : Fin 6) :
    (if plusIncidenceNat i j = 1 then (1 : ℝ) else 0) = (plusIncidenceNat i j : ℝ) := by
  have h := plusIncidenceNat_le_one i j
  have h' : plusIncidenceNat i j = 0 ∨ plusIncidenceNat i j = 1 := by omega
  rcases h' with h' | h' <;> simp [h']

private theorem minusIncidence_cast_indicator (i : Fin 4) (j : Fin 6) :
    (if plusIncidenceNat i j = 0 then (1 : ℝ) else 0) = 1-(plusIncidenceNat i j : ℝ) := by
  have h := plusIncidenceNat_le_one i j
  have h' : plusIncidenceNat i j = 0 ∨ plusIncidenceNat i j = 1 := by omega
  rcases h' with h' | h' <;> simp [h']

private theorem switched_plusIncidence_right {P : Type*} (i : Fin 4) (j : Fin 6) :
    switchedIncidence (plusIncidence P) i (Sum.inl j) = 1-(plusIncidenceNat i j : ℝ) := by
  unfold switchedIncidence
  change (if (∑ i : Fin 4, (plusIncidenceNat i j : ℝ)) = 2 then
    1-(plusIncidenceNat i j : ℝ) else (plusIncidenceNat i j : ℝ)) = _
  rw [← Nat.cast_sum, plusIncidenceNat_col_sum]
  norm_num

private theorem switched_plusIncidence_left {P : Type*} (i : Fin 4) (j : P) :
    switchedIncidence (plusIncidence P) i (Sum.inr j) = 0 := by
  simp [switchedIncidence,plusIncidence]

/-- In the common representation, G_t has exactly the plus incidence block
and zero adjacency inside the four selected vertices. -/
theorem familyPlusAdjacency_blocks (k : Fin 4 → ℕ) (t : ℕ)
    (h : ∀ i, t+1 ≤ k i) (s : FourSelection (fun i => k i-t)) :
    graphAdjacencyArray ((lowerBoundGraph k t).comap (plusSplitEquiv k t h s)) =
      Matrix.fromBlocks 0
        (plusIncidence ((Σ i : Fin 4, Fin (k i-(t+1))) ⊕ (Fin 4 × Fin t)))
        (plusIncidence ((Σ i : Fin 4, Fin (k i-(t+1))) ⊕ (Fin 4 × Fin t)))ᵀ
        (Matrix.of fun u v : FamilyRest k t =>
          graphAdjacencyArray ((lowerBoundGraph k t).comap (plusSplitEquiv k t h s))
            (Sum.inr u) (Sum.inr v)) := by
  classical
  ext u v
  rcases u with (u | (u | (u | u))) <;> rcases v with (v | (v | (v | v))) <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.transpose_apply, Matrix.zero_apply,
      graphAdjacencyArray, SimpleGraph.comap_adj, plusSplitEquiv_selected, plusSplitEquiv_right,
      plusIncidence, lowerBoundGraph, familyIncidence, if_false]
  all_goals first | rfl | exact plusIncidence_cast_indicator _ _ | simp [plusSplitEquiv,plusRearrange,lowerBoundGraph]

/-- In the common representation the adjacency of G_(t+1) is the switched
incidence block, with precisely the same lower-right block as G_t. -/
theorem familyMinusAdjacency_blocks (k : Fin 4 → ℕ) (t : ℕ)
    (h : ∀ i, t+1 ≤ k i) (s : FourSelection (fun i => k i-t))
    (s' : FourSelection (fun _ => t+1)) :
    graphAdjacencyArray ((lowerBoundGraph k (t+1)).comap (minusSplitEquiv k t s')) =
      Matrix.fromBlocks 0
        (switchedIncidence (plusIncidence ((Σ i : Fin 4, Fin (k i-(t+1))) ⊕ (Fin 4 × Fin t))))
        (switchedIncidence (plusIncidence ((Σ i : Fin 4, Fin (k i-(t+1))) ⊕ (Fin 4 × Fin t))))ᵀ
        (Matrix.of fun u v : FamilyRest k t =>
          graphAdjacencyArray ((lowerBoundGraph k t).comap (plusSplitEquiv k t h s))
            (Sum.inr u) (Sum.inr v)) := by
  classical
  ext u v
  cases u with
  | inl i =>
    cases v with
    | inl j => simp [graphAdjacencyArray,lowerBoundGraph,minusSplitEquiv_selected]
    | inr v =>
      cases v with
      | inl j =>
        rw [Matrix.fromBlocks_apply₁₂,switched_plusIncidence_right]
        by_cases hij : plusIncidenceNat i j = 0
        · have hAdj : (lowerBoundGraph k (t+1)).Adj
              (Sum.inr (Sum.inr (i, s' i))) (Sum.inl j) := hij
          simp [graphAdjacencyArray,hAdj,hij]
        · have hAdj : ¬(lowerBoundGraph k (t+1)).Adj
              (Sum.inr (Sum.inr (i, s' i))) (Sum.inl j) := hij
          have hle := plusIncidenceNat_le_one i j
          have hone : plusIncidenceNat i j = 1 := by omega
          simp [graphAdjacencyArray,hAdj,hone]
      | inr j =>
        rw [Matrix.fromBlocks_apply₁₂,switched_plusIncidence_left]
        cases j <;> simp [graphAdjacencyArray,minusSplitEquiv,minusRearrange,lowerBoundGraph]
  | inr u =>
    cases v with
    | inl j =>
      cases u with
      | inl i =>
        rw [Matrix.fromBlocks_apply₂₁,Matrix.transpose_apply,switched_plusIncidence_right]
        by_cases hji : plusIncidenceNat j i = 0
        · have hAdj : (lowerBoundGraph k (t+1)).Adj
              (Sum.inl i) (Sum.inr (Sum.inr (j, s' j))) := hji
          simp [graphAdjacencyArray,hAdj,hji]
        · have hAdj : ¬(lowerBoundGraph k (t+1)).Adj
              (Sum.inl i) (Sum.inr (Sum.inr (j, s' j))) := hji
          have hle := plusIncidenceNat_le_one j i
          have hone : plusIncidenceNat j i = 1 := by omega
          simp [graphAdjacencyArray,hAdj,hone]
      | inr i =>
        rw [Matrix.fromBlocks_apply₂₁,Matrix.transpose_apply,switched_plusIncidence_left]
        cases i <;> simp [graphAdjacencyArray,minusSplitEquiv,minusRearrange,lowerBoundGraph]
    | inr v =>
      rw [Matrix.fromBlocks_apply₂₂]
      change (if (lowerBoundGraph k (t+1)).Adj
        (minusSplitEquiv k t s' (Sum.inr u)) (minusSplitEquiv k t s' (Sum.inr v)) then (1:ℝ) else 0) =
        (if (lowerBoundGraph k t).Adj
          (plusSplitEquiv k t h s (Sum.inr u)) (plusSplitEquiv k t h s (Sum.inr v)) then 1 else 0)
      rw [← familySplit_complement_adj k t h s s' u v]

/-- The graph family represented on Fin n, as required by the risk definition. -/
noncomputable def familyVertexEquiv (k : Fin 4 → ℕ) (t n : ℕ)
    (hk : ∀ i, t ≤ k i) (hn : 6 + ∑ i, k i = n) : FamilyVertex k t ≃ Fin n :=
  Fintype.equivOfCardEq (by rw [lowerBoundGraph_card k t hk, Fintype.card_fin, hn])

noncomputable def familyRootedGraph (k : Fin 4 → ℕ) (t n : ℕ)
    (hk : ∀ i, t ≤ k i) (hplus : ∀ i, 0 < k i-t) (hn : 6 + ∑ i, k i = n) :
    RootedGraph n :=
  let e := familyVertexEquiv k t n hk hn
  ⟨⟨(lowerBoundGraph k t).map e.toEmbedding,
      (SimpleGraph.Iso.map e (lowerBoundGraph k t)).connected_iff.mp
        (lowerBoundGraph_connected k t hplus)⟩, e (Sum.inl 0)⟩

theorem familyRootedGraph_adj (k : Fin 4 → ℕ) (t n : ℕ)
    (hk : ∀ i, t ≤ k i) (hplus : ∀ i, 0 < k i-t) (hn : 6 + ∑ i, k i = n)
    (u v : FamilyVertex k t) :
    (familyRootedGraph k t n hk hplus hn).graph.val.Adj
      (familyVertexEquiv k t n hk hn u) (familyVertexEquiv k t n hk hn v) ↔
        (lowerBoundGraph k t).Adj u v :=
  SimpleGraph.map_adj_apply

/-- The graph classes used in the minimax problem are distinct. -/
theorem familyRootedGraph_isoClass_ne (k : Fin 4 → ℕ) (t s n : ℕ)
    (hts : t < s) (hk : ∀ i, 2 ≤ k i) (hs : ∀ i, s < k i-s)
    (ht₀ : ∀ i, t ≤ k i) (hs₀ : ∀ i, s ≤ k i)
    (ht₁ : ∀ i, 0 < k i-t) (hs₁ : ∀ i, 0 < k i-s)
    (hn : 6 + ∑ i, k i = n) :
    (familyRootedGraph k t n ht₀ ht₁ hn).graph.isoClass ≠
      (familyRootedGraph k s n hs₀ hs₁ hn).graph.isoClass := by
  intro h
  obtain ⟨e⟩ := isoClass_eq_iff.mp h
  let et := SimpleGraph.Iso.map (familyVertexEquiv k t n ht₀ hn) (lowerBoundGraph k t)
  let es := SimpleGraph.Iso.map (familyVertexEquiv k s n hs₀ hn) (lowerBoundGraph k s)
  exact lowerBoundGraph_nonisomorphic_of_lt k t s hts hk hs ⟨et.trans (e.trans es.symm)⟩

end Family


section BiasedLaws

variable {n : ℕ} [Nontrivial (Fin n)] {m : ℕ+}

/-- The plus vertices in the actual labelled graph. -/
noncomputable def familyPlusEmbedding (k : Fin 4 → ℕ) (t n : ℕ)
    (hk : ∀ i, t ≤ k i) (hn : 6 + ∑ i, k i = n) :
    (Σ i : Fin 4, Fin (k i-t)) ↪ Fin n where
  toFun x := familyVertexEquiv k t n hk hn (Sum.inr (Sum.inl x))
  inj' := by
    intro x y h
    exact Sum.inl.inj (Sum.inr.inj ((familyVertexEquiv k t n hk hn).injective h))

/-- The minus vertices in the actual labelled graph. -/
noncomputable def familyMinusEmbedding (k : Fin 4 → ℕ) (t n : ℕ)
    (hk : ∀ i, t ≤ k i) (hn : 6 + ∑ i, k i = n) :
    (Σ _ : Fin 4, Fin t) ↪ Fin n where
  toFun x := familyVertexEquiv k t n hk hn (Sum.inr (Sum.inr (x.1,x.2)))
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    have he : (i,a) = (j,b) :=
      Sum.inr.inj (Sum.inr.inj ((familyVertexEquiv k t n hk hn).injective h))
    cases he
    rfl

/-- The two colour densities in Section 3.2. -/
noncomputable def familyPlusDensity (k : Fin 4 → ℕ) (t n : ℕ)
    (hk : ∀ i, t ≤ k i) (hn : 6 + ∑ i, k i = n) (m : ℕ+) :
    VertexColouring n m → ℝ :=
  countDensity (selectionEvent (familyPlusEmbedding k t n hk hn))
    (1 / ((m : ℕ) : ℝ)^3)

noncomputable def familyMinusDensity (k : Fin 4 → ℕ) (t n : ℕ)
    (hk : ∀ i, t ≤ k i) (hn : 6 + ∑ i, k i = n) (m : ℕ+) :
    VertexColouring n m → ℝ :=
  countDensity (selectionEvent (familyMinusEmbedding k t n hk hn))
    (1 / ((m : ℕ) : ℝ)^3)

private theorem selectionEvent_iff_constant {V C : Type*} [DecidableEq V]
    {k : Fin 4 → ℕ} (e : (Σ i : Fin 4, Fin (k i)) ↪ V)
    (s : FourSelection k) (ξ : V → C) :
    ξ ∈ selectionEvent e s ↔ ∀ i : Fin 4, ξ (e ⟨i,s i⟩) = ξ (e ⟨0,s 0⟩) := by
  classical
  change monochromatic ξ (fourSelectionSet e s) ↔ _
  constructor
  · intro h i
    apply h <;> apply Finset.mem_image.mpr
    · exact ⟨i,Finset.mem_univ _,rfl⟩
    · exact ⟨0,Finset.mem_univ _,rfl⟩
  · intro h u v hu hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact (h i).trans (h j).symm

private def colourRelabelling {V C : Type*} (e f : V ≃ Fin n) :
    Equiv.Perm (Fin n → C) where
  toFun ξ := ξ ∘ e ∘ f.symm
  invFun η := η ∘ f ∘ e.symm
  left_inv ξ := by funext x; simp [Function.comp_def]
  right_inv η := by funext x; simp [Function.comp_def]

/-- The matrix comparison is applicable to every prescribed pair of
selections in the two graphs. -/
theorem familyFixedColourRecordLaw_switch (k : Fin 4 → ℕ) (t : ℕ)
    (h : ∀ i, t+1 ≤ k i) (hp : ∀ i, 0 < k i-t)
    (hp' : ∀ i, 0 < k i-(t+1)) (hn : 6 + ∑ i, k i = n)
    (s : FourSelection (fun i => k i-t))
    (s' : FourSelection (fun _ => t+1))
    (ξ η : VertexColouring n m)
    (hc : ξ ∘ ((plusSplitEquiv k t h s).trans
      (familyVertexEquiv k t n (fun i => by have := h i; omega) hn)) =
      η ∘ ((minusSplitEquiv k t s').trans (familyVertexEquiv k (t+1) n h hn)))
    (hm : ξ ∈ selectionEvent (familyPlusEmbedding k t n (fun i => by have := h i; omega) hn) s) :
    fixedColourRecordLaw (familyRootedGraph k t n (fun i => by have := h i; omega) hp hn) ξ =
      fixedColourRecordLaw (familyRootedGraph k (t+1) n h hp' hn) η := by
  classical
  let ht : ∀ i, t ≤ k i := fun i => by have := h i; omega
  let G := familyRootedGraph k t n ht hp hn
  let H := familyRootedGraph k (t+1) n h hp' hn
  let e := (plusSplitEquiv k t h s).trans (familyVertexEquiv k t n ht hn)
  let f := (minusSplitEquiv k t s').trans (familyVertexEquiv k (t+1) n h hn)
  let P := (Σ i : Fin 4, Fin (k i-(t+1))) ⊕ (Fin 4 × Fin t)
  let M := plusIncidence P
  let A₀ : Matrix (FamilyRest k t) (FamilyRest k t) ℝ := Matrix.of fun u v =>
    graphAdjacencyArray ((lowerBoundGraph k t).comap (plusSplitEquiv k t h s))
      (Sum.inr u) (Sum.inr v)
  have hGadj : graphAdjacencyArray (G.graph.val.comap e) =
      graphAdjacencyArray ((lowerBoundGraph k t).comap (plusSplitEquiv k t h s)) := by
    ext u v
    change (if G.graph.val.Adj (e u) (e v) then (1:ℝ) else 0) =
      (if (lowerBoundGraph k t).Adj (plusSplitEquiv k t h s u)
        (plusSplitEquiv k t h s v) then 1 else 0)
    by_cases hGuv : G.graph.val.Adj (e u) (e v)
    · have hLuv : (lowerBoundGraph k t).Adj (plusSplitEquiv k t h s u)
          (plusSplitEquiv k t h s v) :=
        (familyRootedGraph_adj k t n ht hp hn _ _).mp hGuv
      simp [hGuv,hLuv]
    · have hLuv : ¬(lowerBoundGraph k t).Adj (plusSplitEquiv k t h s u)
          (plusSplitEquiv k t h s v) := fun hLuv =>
        hGuv ((familyRootedGraph_adj k t n ht hp hn _ _).mpr hLuv)
      simp [hGuv,hLuv]
  have hHadj : graphAdjacencyArray (H.graph.val.comap f) =
      graphAdjacencyArray ((lowerBoundGraph k (t+1)).comap (minusSplitEquiv k t s')) := by
    ext u v
    change (if H.graph.val.Adj (f u) (f v) then (1:ℝ) else 0) =
      (if (lowerBoundGraph k (t+1)).Adj (minusSplitEquiv k t s' u)
        (minusSplitEquiv k t s' v) then 1 else 0)
    by_cases hHuv : H.graph.val.Adj (f u) (f v)
    · have hLuv : (lowerBoundGraph k (t+1)).Adj (minusSplitEquiv k t s' u)
          (minusSplitEquiv k t s' v) :=
        (familyRootedGraph_adj k (t+1) n h hp' hn _ _).mp hHuv
      simp [hHuv,hLuv]
    · have hLuv : ¬(lowerBoundGraph k (t+1)).Adj (minusSplitEquiv k t s' u)
          (minusSplitEquiv k t s' v) := fun hLuv =>
        hHuv ((familyRootedGraph_adj k (t+1) n h hp' hn _ _).mpr hLuv)
      simp [hHuv,hLuv]
  have hG' : graphAdjacencyArray (G.graph.val.comap e) =
      Matrix.fromBlocks 0 M Mᵀ A₀ := hGadj.trans (familyPlusAdjacency_blocks k t h s)
  have hH' : graphAdjacencyArray (H.graph.val.comap f) =
      Matrix.fromBlocks 0 (switchedIncidence M) (switchedIncidence M)ᵀ A₀ :=
    hHadj.trans (familyMinusAdjacency_blocks k t h s s')
  have hmono : ∀ i : Fin 4, ξ (e (Sum.inl i)) = ξ (e (Sum.inl 0)) := by
    intro i
    have hm' := (selectionEvent_iff_constant _ s ξ).mp hm i
    simpa [e, familyPlusEmbedding] using hm'
  have hroot : e (Sum.inr (Sum.inl 0)) = G.root := rfl
  have hroot' : f (Sum.inr (Sum.inl 0)) = H.root := rfl
  exact fixedColourRecordLaw_eq_of_relabelledSwitch G H e f ξ η hc _
    hmono M A₀ (plusIncidence_col_sum P) 3 (plusIncidence_row_sum P)
    (Sum.inl 0) hroot hroot' hG' hH'

/-- The uniform-colouring expectations with the two prescribed
monochromatic selections coincide, before the averaging over selections.
The test is the probability of any measurable set of records. -/
theorem familySelectionExpectation_eq (k : Fin 4 → ℕ) (t : ℕ)
    (h : ∀ i, t+1 ≤ k i) (hp : ∀ i, 0 < k i-t)
    (hp' : ∀ i, 0 < k i-(t+1)) (hn : 6 + ∑ i, k i = n)
    (s : FourSelection (fun i => k i-t))
    (s' : FourSelection (fun _ => t+1))
    (A : Set (ColourRecord m)) :
    finiteMean (fun ξ : VertexColouring n m =>
      finiteEventIndicator (selectionEvent (familyPlusEmbedding k t n
        (fun i => by have := h i; omega) hn) s) ξ *
        (fixedColourRecordLaw
          (familyRootedGraph k t n (fun i => by have := h i; omega) hp hn) ξ).real A) =
    finiteMean (fun η : VertexColouring n m =>
      finiteEventIndicator (selectionEvent (familyMinusEmbedding k (t+1) n h hn) s') η *
        (fixedColourRecordLaw (familyRootedGraph k (t+1) n h hp' hn) η).real A) := by
  classical
  let ht : ∀ i, t ≤ k i := fun i => by have := h i; omega
  let G := familyRootedGraph k t n ht hp hn
  let H := familyRootedGraph k (t+1) n h hp' hn
  let e := (plusSplitEquiv k t h s).trans (familyVertexEquiv k t n ht hn)
  let f := (minusSplitEquiv k t s').trans (familyVertexEquiv k (t+1) n h hn)
  let p : Equiv.Perm (VertexColouring n m) := colourRelabelling e f
  let E := selectionEvent (C := Fin (m:ℕ)) (familyPlusEmbedding k t n ht hn) s
  let F := selectionEvent (C := Fin (m:ℕ)) (familyMinusEmbedding k (t+1) n h hn) s'
  have hcol (ξ : VertexColouring n m) : ξ ∘ e = (p ξ) ∘ f := by
    funext x
    simp [p,colourRelabelling,Function.comp_def]
  have hevent (ξ : VertexColouring n m) : ξ ∈ E ↔ p ξ ∈ F := by
    rw [selectionEvent_iff_constant, selectionEvent_iff_constant]
    have h₁ (i : Fin 4) : ξ ((familyPlusEmbedding k t n ht hn) ⟨i,s i⟩) =
        p ξ ((familyMinusEmbedding k (t+1) n h hn) ⟨i,s' i⟩) := by
      have hh := congrFun (hcol ξ) (Sum.inl i)
      simpa [e,f,familyPlusEmbedding,familyMinusEmbedding] using hh
    simp_rw [h₁]
  have hterm (ξ : VertexColouring n m) :
      finiteEventIndicator E ξ * (fixedColourRecordLaw G ξ).real A =
        finiteEventIndicator F (p ξ) * (fixedColourRecordLaw H (p ξ)).real A := by
    by_cases hh : ξ ∈ E
    · have hh' := (hevent ξ).mp hh
      have hμ := familyFixedColourRecordLaw_switch (m := m) k t h hp hp' hn s s'
        ξ (p ξ) (hcol ξ) hh
      simp [finiteEventIndicator,hh,hh',hμ,G,H]
    · have hh' : p ξ ∉ F := fun h' => hh ((hevent ξ).mpr h')
      simp [finiteEventIndicator,hh,hh']
  change finiteMean (fun ξ => finiteEventIndicator E ξ * (fixedColourRecordLaw G ξ).real A) =
    finiteMean (fun η => finiteEventIndicator F η * (fixedColourRecordLaw H η).real A)
  simp_rw [hterm]
  exact finiteMean_comp_perm p
    (fun η : VertexColouring n m => finiteEventIndicator F η * (fixedColourRecordLaw H η).real A)

private theorem familyDensity_mean {k : Fin 4 → ℕ} (e : (Σ i : Fin 4, Fin (k i)) ↪ Fin n)
    (hk : ∀ i, 0 < k i) :
    finiteMean (countDensity (selectionEvent (C := Fin (m:ℕ)) e)
      (1 / ((m:ℕ):ℝ)^3)) = 1 := by
  letI : Nonempty (Fin (m:ℕ)) := ⟨⟨0,m.pos⟩⟩
  letI : Nonempty (FourSelection k) := ⟨fun i => ⟨0,hk i⟩⟩
  apply finiteMean_countDensity _ (by positivity)
  intro s
  simpa using (selectionEvent_mean (C := Fin (m:ℕ)) e s)

/-- Equation (biased-equality) in the manuscript: the actual weighted
colour-record measures of consecutive graphs agree. The proof uses the
uniform choice of plus and minus selections and the explicit switching
comparison above. -/
theorem familyBiasedRecordMeasure_eq (k : Fin 4 → ℕ) (t : ℕ)
    (h : ∀ i, t+1 ≤ k i) (hp : ∀ i, 0 < k i-t)
    (hp' : ∀ i, 0 < k i-(t+1)) (hn : 6 + ∑ i, k i = n) :
    weightedColourRecordMeasure
      (familyRootedGraph k t n (fun i => by have := h i; omega) hp hn)
      (familyPlusDensity k t n (fun i => by have := h i; omega) hn m) =
    weightedColourRecordMeasure
      (familyRootedGraph k (t+1) n h hp' hn)
      (familyMinusDensity k (t+1) n h hn m) := by
  classical
  let ht : ∀ i, t ≤ k i := fun i => by have := h i; omega
  let G := familyRootedGraph k t n ht hp hn
  let H := familyRootedGraph k (t+1) n h hp' hn
  let E := selectionEvent (C := Fin (m:ℕ)) (familyPlusEmbedding k t n ht hn)
  let F := selectionEvent (C := Fin (m:ℕ)) (familyMinusEmbedding k (t+1) n h hn)
  let p : ℝ := 1 / ((m:ℕ):ℝ)^3
  letI : Nonempty (FourSelection (fun i => k i-t)) := ⟨fun i => ⟨0,hp i⟩⟩
  letI : Nonempty (FourSelection (fun _ : Fin 4 => t+1)) := ⟨fun _ => (0 : Fin (t+1))⟩
  have hw : ∀ ξ, 0 ≤ countDensity E p ξ := countDensity_nonneg E (by positivity)
  have hz : ∀ ξ, 0 ≤ countDensity F p ξ := countDensity_nonneg F (by positivity)
  have hwmean : finiteMean (countDensity E p) = 1 :=
    familyDensity_mean (familyPlusEmbedding k t n ht hn) hp
  have hzmean : finiteMean (countDensity F p) = 1 :=
    familyDensity_mean (familyMinusEmbedding k (t+1) n h hn) (fun _ => Nat.zero_lt_succ t)
  letI : IsProbabilityMeasure (weightedColourRecordMeasure G (countDensity E p)) :=
    weightedColourRecordMeasure_isProbability G _ hw hwmean
  letI : IsProbabilityMeasure (weightedColourRecordMeasure H (countDensity F p)) :=
    weightedColourRecordMeasure_isProbability H _ hz hzmean
  change weightedColourRecordMeasure G (countDensity E p) =
    weightedColourRecordMeasure H (countDensity F p)
  ext A hA
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (weightedColourRecordMeasure G (countDensity E p)).real A =
    (weightedColourRecordMeasure H (countDensity F p)).real A
  rw [weightedColourRecordMeasure_real G _ hw hA,
    weightedColourRecordMeasure_real H _ hz hA,
    finiteMean_countDensity_mul, finiteMean_countDensity_mul]
  let a : FourSelection (fun i => k i-t) → ℝ := fun s =>
    finiteMean (fun ξ => finiteEventIndicator (E s) ξ * (fixedColourRecordLaw G ξ).real A) / p
  let b : FourSelection (fun _ : Fin 4 => t+1) → ℝ := fun s =>
    finiteMean (fun ξ => finiteEventIndicator (F s) ξ * (fixedColourRecordLaw H ξ).real A) / p
  change finiteMean a = finiteMean b
  have heq (s : FourSelection (fun i => k i-t)) (s' : FourSelection (fun _ : Fin 4 => t+1)) :
      a s = b s' := by
    dsimp [a,b]
    rw [familySelectionExpectation_eq (m := m) k t h hp hp' hn s s' A]
  let s₀ : FourSelection (fun i => k i-t) := fun i => ⟨0,hp i⟩
  let s₁ : FourSelection (fun _ : Fin 4 => t+1) := fun _ => (0 : Fin (t+1))
  have ha : a = fun _ => b s₁ := funext (fun s => heq s s₁)
  have hb : b = fun _ => b s₁ := funext (fun s => (heq s₀ s).symm.trans (heq s₀ s₁))
  rw [ha,hb,finiteMean_const,finiteMean_const]

end BiasedLaws


section FiniteLowerBounds

variable {n : ℕ} [Nontrivial (Fin n)] {m : ℕ+}

/-- The common bound for the centered second moments of the two densities. -/
noncomputable def selectionVarianceBound (m K : ℝ) : ℝ :=
  6*m/K^2 + 4*m^2/K^3 + m^3/K^4

private theorem familyDensity_variance {k : Fin 4 → ℕ}
    (e : (Σ i : Fin 4, Fin (k i)) ↪ Fin n)
    {K : ℝ} (hK : 0 < K) (hk : ∀ i, K ≤ (k i : ℝ)) :
    finiteMean (fun ξ : VertexColouring n m =>
      (countDensity (selectionEvent e) (1 / ((m:ℕ):ℝ)^3) ξ-1)^2) ≤
        selectionVarianceBound (m:ℕ) K := by
  letI : Nonempty (Fin (m:ℕ)) := ⟨⟨0,m.pos⟩⟩
  simpa [selectionVarianceBound] using
    (fourSelection_countDensity_variance_le (C := Fin (m:ℕ)) e hK hk)

/-- The nonasymptotic two-graph lower bound for the actual minimax risk,
using the explicit graph family and the proved equality of its biased
observation laws. -/
theorem graphReconstructionRisk_ge_family (k : Fin 4 → ℕ) (t : ℕ)
    (h : ∀ i, t+1 ≤ k i)
    (hsize : ∀ i, t+1 < k i-(t+1))
    (hn : 6 + ∑ i, k i = n)
    {K : ℝ} (hK : 0 < K)
    (hplus : ∀ i, K ≤ ((k i-t : ℕ):ℝ))
    (hminus : K ≤ ((t+1:ℕ):ℝ)) :
    1/(4*(1+selectionVarianceBound (m:ℕ) K)) ≤ graphReconstructionRisk n m := by
  classical
  let ht : ∀ i, t ≤ k i := fun i => by have := h i; omega
  have hp (i : Fin 4) : 0 < k i-t := by have := hsize i; omega
  have hp' (i : Fin 4) : 0 < k i-(t+1) := by have := hsize i; omega
  have hk (i : Fin 4) : 2 ≤ k i := by have := hsize i; omega
  let G := familyRootedGraph k t n ht hp hn
  let H := familyRootedGraph k (t+1) n h hp' hn
  let E := selectionEvent (C := Fin (m:ℕ)) (familyPlusEmbedding k t n ht hn)
  let F := selectionEvent (C := Fin (m:ℕ)) (familyMinusEmbedding k (t+1) n h hn)
  let p : ℝ := 1/((m:ℕ):ℝ)^3
  let w := countDensity E p
  let z := countDensity F p
  have hw : ∀ ξ, 0 ≤ w ξ := countDensity_nonneg E (by positivity)
  have hz : ∀ ξ, 0 ≤ z ξ := countDensity_nonneg F (by positivity)
  have hwmean : finiteMean w = 1 := familyDensity_mean
    (familyPlusEmbedding k t n ht hn) hp
  have hzmean : finiteMean z = 1 := familyDensity_mean
    (familyMinusEmbedding k (t+1) n h hn) (fun _ => Nat.zero_lt_succ t)
  have hne : G.graph.isoClass ≠ H.graph.isoClass :=
    familyRootedGraph_isoClass_ne k t (t+1) n (by omega) hk hsize ht h hp hp' hn
  have hvarw : finiteMean (fun ξ => (w ξ-1)^2) ≤ selectionVarianceBound (m:ℕ) K :=
    familyDensity_variance (familyPlusEmbedding k t n ht hn) hK hplus
  have hvarz : finiteMean (fun ξ => (z ξ-1)^2) ≤ selectionVarianceBound (m:ℕ) K :=
    familyDensity_variance (familyMinusEmbedding k (t+1) n h hn) hK (fun _ => hminus)
  rw [finiteMean_density_centered_sq _ hwmean] at hvarw
  rw [finiteMean_density_centered_sq _ hzmean] at hvarz
  have hB : 0 < 1+selectionVarianceBound (m:ℕ) K := by
    unfold selectionVarianceBound
    positivity
  exact minimaxErrorFor_ge_of_equal_weightedRecordMeasures G H hne w z hw hz
    hwmean hzmean hB (by linarith only [hvarw]) (by linarith only [hvarz])
    (familyBiasedRecordMeasure_eq (m := m) k t h hp hp' hn)

/-- Consecutive members of the family satisfy the distance bound required
in the many-graph comparison. -/
theorem familyRecordEvent_distance_le (k : Fin 4 → ℕ) (t : ℕ)
    (h : ∀ i, t+1 ≤ k i) (hp : ∀ i, 0 < k i-t)
    (hp' : ∀ i, 0 < k i-(t+1)) (hn : 6 + ∑ i, k i = n)
    {K : ℝ} (hK : 0 < K)
    (hplus : ∀ i, K ≤ ((k i-t:ℕ):ℝ))
    (hminus : K ≤ ((t+1:ℕ):ℝ))
    {N : Type*} [MeasurableSpace N] (ν : Measure N) [IsProbabilityMeasure ν]
    {A : Set (ColourRecord m × N)} (hA : MeasurableSet A) :
    |((colourRecordLaw (familyRootedGraph k t n
        (fun i => by have := h i; omega) hp hn) m : Measure _).prod ν).real A -
      ((colourRecordLaw (familyRootedGraph k (t+1) n h hp' hn) m : Measure _).prod ν).real A|
        ≤ 2*Real.sqrt (selectionVarianceBound (m:ℕ) K) := by
  let ht : ∀ i, t ≤ k i := fun i => by have := h i; omega
  let G := familyRootedGraph k t n ht hp hn
  let H := familyRootedGraph k (t+1) n h hp' hn
  let w := familyPlusDensity k t n ht hn m
  let z := familyMinusDensity k (t+1) n h hn m
  have hw : ∀ ξ, 0 ≤ w ξ := countDensity_nonneg _ (by positivity)
  have hz : ∀ ξ, 0 ≤ z ξ := countDensity_nonneg _ (by positivity)
  have heq : weightedColourRecordMeasure G w = weightedColourRecordMeasure H z :=
    familyBiasedRecordMeasure_eq (m := m) k t h hp hp' hn
  have h₁ := familyDensity_variance (m := m) (familyPlusEmbedding k t n ht hn) hK hplus
  have h₂ := familyDensity_variance (m := m) (familyMinusEmbedding k (t+1) n h hn) hK
    (fun _ => hminus)
  change finiteMean (fun ξ => (w ξ-1)^2) ≤ _ at h₁
  change finiteMean (fun ξ => (z ξ-1)^2) ≤ _ at h₂
  have hdist := colourRecordLaw_prod_event_abs_le_of_equal_weighted G H ν w z hw hz heq hA
  exact hdist.trans (by
    have ha := Real.sqrt_le_sqrt h₁
    have hb := Real.sqrt_le_sqrt h₂
    linarith only [ha,hb])

/-- The many-graph lower bound for any interval of admissible parameters
of the explicit family. All observation-law comparisons are supplied by
the preceding switching and variance results. -/
theorem graphReconstructionRisk_ge_family_interval (k : Fin 4 → ℕ)
    (t₀ L : ℕ) (hL : 0<L)
    (hn : 6 + ∑ i, k i = n)
    (hk : ∀ i, 2 ≤ k i)
    (hsize : ∀ t : ℕ, t₀ ≤ t → t < t₀+L → ∀ i, t < k i-t)
    {K : ℝ} (hK : 0 < K)
    (hplus : ∀ t : ℕ, t₀ ≤ t → t < t₀+L → ∀ i, K ≤ ((k i-t:ℕ):ℝ))
    (hminus : K ≤ (t₀:ℝ)) :
    1-1/(L:ℝ)-2*(L:ℝ)*Real.sqrt (selectionVarianceBound (m:ℕ) K) ≤
      graphReconstructionRisk n m := by
  classical
  have ht (j : Fin L) (i : Fin 4) : t₀+j.val ≤ k i := by
    have h := hsize (t₀+j.val) (by omega) (by have := j.isLt; omega) i
    omega
  have hp (j : Fin L) (i : Fin 4) : 0 < k i-(t₀+j.val) := by
    have h := hsize (t₀+j.val) (by omega) (by have := j.isLt; omega) i
    omega
  let G : Fin L → RootedGraph n :=
    fun j => familyRootedGraph k (t₀+j.val) n (ht j) (hp j) hn
  have hinj : Function.Injective (fun j => (G j).graph.isoClass) := by
    intro i j he
    by_contra hne
    have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval with hij | hji
    · have h' := familyRootedGraph_isoClass_ne k (t₀+i.val) (t₀+j.val) n
        (by omega) hk (hsize _ (by omega) (by have := j.isLt; omega))
        (ht i) (ht j) (hp i) (hp j) hn
      exact h' he
    · have h' := familyRootedGraph_isoClass_ne k (t₀+j.val) (t₀+i.val) n
        (by omega) hk (hsize _ (by omega) (by have := i.isLt; omega))
        (ht j) (ht i) (hp j) (hp i) hn
      exact h' he.symm
  let δ : ℝ := 2*Real.sqrt (selectionVarianceBound (m:ℕ) K)
  have hlower := graphReconstructionRisk_ge_of_consecutive (m := m) hL G hinj
    (δ := δ) (by dsimp [δ]; positivity) (by
      intro N _ ν _ i hi A hA
      have hs : ∀ j : Fin 4, (t₀+i)+1 ≤ k j := by
        intro j
        have hh := ht ⟨i+1,hi⟩ j
        simpa [Nat.add_assoc] using hh
      have hpi : ∀ j : Fin 4, 0 < k j-(t₀+i) := hp ⟨i,by omega⟩
      have hpj : ∀ j : Fin 4, 0 < k j-((t₀+i)+1) := by
        intro j
        simpa [Nat.add_assoc] using hp ⟨i+1,hi⟩ j
      have hkm : K ≤ (((t₀+i)+1:ℕ):ℝ) :=
        hminus.trans (by exact_mod_cast (show t₀ ≤ (t₀+i)+1 by omega))
      have hdist := familyRecordEvent_distance_le (m := m) k (t₀+i)
        hs hpi hpj hn hK (hplus _ (by omega) (by omega)) hkm ν hA
      rw [abs_sub_comm] at hdist
      simpa [G,δ,Nat.add_assoc] using hdist)
  calc
    _ = 1-1/(L:ℝ)-(L:ℝ)*δ := by dsimp [δ]; ring
    _ ≤ _ := hlower

end FiniteLowerBounds

end GraphReconstruction
