module

public import GraphReconstruction.ReconstructionAlgebra
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Recovery inside colour classes of size at most three

These lemmas implement the weighted intersection tests and the degree
recovery arguments in Steps 2, 3 and 5 of Proposition 2.2.
-/

@[expose] public section

open scoped BigOperators

namespace GraphReconstruction

section WeightedIntersections

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The weighted sum over the intersection of two sets. -/
noncomputable def weightedIntersection (w : V → ℝ) (s t : Finset V) : ℝ :=
  ∑ v : V, if v ∈ s ∧ v ∈ t then w v else 0

/-- Positive weights detect whether the two sets are disjoint. -/
theorem weightedIntersection_eq_zero_iff {w : V → ℝ} (hw : ∀ v, 0 < w v)
    (s t : Finset V) : weightedIntersection w s t = 0 ↔ Disjoint s t := by
  classical
  unfold weightedIntersection
  constructor
  · intro h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun v (_ : v ∈ (Finset.univ : Finset V)) => by
        split_ifs <;> first | exact (hw v).le | exact le_rfl)).mp h
    apply Finset.disjoint_left.mpr
    intro v hs ht
    have hzero := hz v (Finset.mem_univ v)
    simp only [if_pos (show v ∈ s ∧ v ∈ t from ⟨hs, ht⟩)] at hzero
    exact (ne_of_gt (hw v)) hzero
  · intro h
    apply Finset.sum_eq_zero
    intro v _
    exact if_neg (fun hv => Finset.disjoint_left.mp h hv.1 hv.2)

/-- The difference of the two diagonal entries and twice the intersection
entry is the weighted sum over the symmetric difference. -/
theorem weightedIntersection_difference (w : V → ℝ) (s t : Finset V) :
    weightedIntersection w s s + weightedIntersection w t t -
      2 * weightedIntersection w s t =
      ∑ v : V, if (v ∈ s ∧ v ∉ t) ∨ (v ∉ s ∧ v ∈ t) then w v else 0 := by
  classical
  unfold weightedIntersection
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hs : v ∈ s <;> by_cases ht : v ∈ t <;>
    simp [hs, ht] <;> ring

/-- Equality of two sets is detected by their weighted intersection entries. -/
theorem weightedIntersection_eq_iff {w : V → ℝ} (hw : ∀ v, 0 < w v)
    (s t : Finset V) :
    weightedIntersection w s s + weightedIntersection w t t =
      2 * weightedIntersection w s t ↔ s = t := by
  classical
  constructor
  · intro h
    have hsum : (∑ v : V, if (v ∈ s ∧ v ∉ t) ∨ (v ∉ s ∧ v ∈ t) then w v else 0) = 0 := by
      rw [← weightedIntersection_difference, h, sub_self]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun v (_ : v ∈ (Finset.univ : Finset V)) => by
        split_ifs <;> first | exact (hw v).le | exact le_rfl)).mp hsum
    ext v
    by_contra hn
    have hn' : (v ∈ s ∧ v ∉ t) ∨ (v ∉ s ∧ v ∈ t) := by
      by_cases hs : v ∈ s <;> by_cases ht : v ∈ t <;> simp_all
    have hzero := hz v (Finset.mem_univ v)
    simp only [if_pos hn'] at hzero
    exact (ne_of_gt (hw v)) hzero
  · rintro rfl
    ring

end WeightedIntersections

/-- The sum of two positive degrees and the sum of their reciprocals
determine the two degrees up to permutation. -/
theorem degree_pair_unique {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : a + b = c + d) (hi : a⁻¹ + b⁻¹ = c⁻¹ + d⁻¹) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h₁ : a⁻¹ + b⁻¹ = (a + b) / (a * b) := by
    field_simp [ne_of_gt ha, ne_of_gt hb] <;> ring
  have h₂ : c⁻¹ + d⁻¹ = (c + d) / (c * d) := by
    field_simp [ne_of_gt hc, ne_of_gt hd] <;> ring
  rw [h₁, h₂] at hi
  have hcross := (div_eq_div_iff (ne_of_gt (mul_pos ha hb))
    (ne_of_gt (mul_pos hc hd))).mp hi
  rw [← hs] at hcross
  have hz : (a + b) * (a * b - c * d) = 0 := by
    nlinarith only [hcross]
  have hp : a * b = c * d :=
    sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (ne_of_gt (add_pos ha hb)))
  have hroot : (a - c) * (a - d) = 0 := by
    have hmul := congrArg (fun x : ℝ => a * x) hs
    dsimp at hmul
    nlinarith only [hmul, hp]
  rcases mul_eq_zero.mp hroot with h | h
  · have hac := sub_eq_zero.mp h
    exact Or.inl ⟨hac, by linarith only [hs, hac]⟩
  · have had := sub_eq_zero.mp h
    exact Or.inr ⟨had, by linarith only [hs, had]⟩

/-- For three vertices, the internal degrees determine each internal edge. -/
theorem three_vertex_edge_formula (e₁₂ e₁₃ e₂₃ : ℝ) :
    e₁₂ = ((e₁₂ + e₁₃) + (e₁₂ + e₂₃) - (e₁₃ + e₂₃)) / 2 := by
  ring

/-- Two symmetric zero-diagonal adjacency arrays on three vertices with
the same row sums coincide. -/
theorem three_vertex_edges_unique {A B : Fin 3 → Fin 3 → ℝ}
    (hAs : ∀ i j, A i j = A j i) (hBs : ∀ i j, B i j = B j i)
    (hAd : ∀ i, A i i = 0) (hBd : ∀ i, B i i = 0)
    (hrow : ∀ i, ∑ j, A i j = ∑ j, B i j) : A = B := by
  have h0 := hrow 0
  have h1 := hrow 1
  have h2 := hrow 2
  simp only [Fin.sum_univ_three, hAd, hBd, zero_add, add_zero] at h0 h1 h2
  rw [hAs 1 0, hBs 1 0] at h1
  rw [hAs 2 0, hBs 2 0, hAs 2 1, hBs 2 1] at h2
  have h01 : A 0 1 = B 0 1 := by linarith only [h0, h1, h2]
  have h02 : A 0 2 = B 0 2 := by linarith only [h0, h1, h2]
  have h12 : A 1 2 = B 1 2 := by linarith only [h0, h1, h2]
  funext i j
  fin_cases i <;> fin_cases j
  all_goals first
    | rw [hAd, hBd]
    | exact h01
    | exact h02
    | exact h12
    | rw [hAs, hBs]; first | exact h01 | exact h02 | exact h12


section ThreeVertexSubsets

/-!
We identify a one-element set with its element, and a two-element set with
the element of its complement. The pairwise equality and disjointness tests
identify when two such sets represent the same vertex. The following finite
checks involve only sets of at most three vertices. They use ordinary
decidable reflection, not native computation.
-/

private def represents (A : Finset (Fin 3)) (x : Fin 3) : Prop :=
  (A.card = 1 ∧ A = {x}) ∨ (A.card = 2 ∧ A = ({x} : Finset (Fin 3))ᶜ)

private instance (A : Finset (Fin 3)) (x : Fin 3) : Decidable (represents A x) := by
  unfold represents
  infer_instance

private theorem represents_exists :
    ∀ A : Finset (Fin 3), A.card = 1 ∨ A.card = 2 → ∃ x : Fin 3, represents A x := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem represents_same :
    ∀ (A B : Finset (Fin 3)) (x y : Fin 3),
      represents A x → represents B y →
      (x = y ↔ (A.card = B.card ∧ A = B) ∨ (A.card ≠ B.card ∧ Disjoint A B)) := by
  decide

private theorem trivial_subsets_same_card :
    ∀ A B : Finset (Fin 3), A.card = B.card → ¬ (A.card = 1 ∨ A.card = 2) →
      (A = ∅ ∧ B = ∅) ∨ (A = Finset.univ ∧ B = Finset.univ) := by
  decide

/-- Every injective partial function on three vertices extends to a permutation.
We express the partial function with an option-valued function. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem extend_three_partial :
    ∀ f : Fin 3 → Option (Fin 3),
      (∀ x y z : Fin 3, f x = some z → f y = some z → x = y) →
      ∃ g : Fin 3 → Fin 3, (∀ x y : Fin 3, g x = g y → x = y) ∧
        (∀ x z : Fin 3, f x = some z → g x = z) := by
  decide

/-- Step 2 of Proposition 2.2 for a class of three vertices.
The sizes, equality relations, and disjointness relations of the family of
subsets determine that family up to a single permutation of the vertices. -/
theorem three_vertex_subset_family_unique {ι : Type*}
    (S T : ι → Finset (Fin 3))
    (hcard : ∀ i, (S i).card = (T i).card)
    (heq : ∀ i j, S i = S j ↔ T i = T j)
    (hdisj : ∀ i j, Disjoint (S i) (S j) ↔ Disjoint (T i) (T j)) :
    ∃ e : Equiv.Perm (Fin 3), ∀ i v, v ∈ S i ↔ e v ∈ T i := by
  classical
  let rel : Fin 3 → Fin 3 → Prop := fun x y =>
    ∃ i, represents (S i) x ∧ represents (T i) y
  have hrel : ∀ x y x' y', rel x y → rel x' y' → (x = x' ↔ y = y') := by
    intro x y x' y' h h'
    obtain ⟨i, hi, hj⟩ := h
    obtain ⟨j, hi', hj'⟩ := h'
    rw [represents_same (S i) (S j) x x' hi hi',
      represents_same (T i) (T j) y y' hj hj',
      hcard i, hcard j, heq i j, hdisj i j]
  let f : Fin 3 → Option (Fin 3) := fun x =>
    if h : ∃ y, rel x y then some (Classical.choose h) else none
  have hf_of_rel (x y : Fin 3) (hxy : rel x y) : f x = some y := by
    dsimp only [f]
    let h : ∃ z, rel x z := ⟨y, hxy⟩
    rw [dif_pos h]
    congr 1
    exact (hrel x (Classical.choose h) x y (Classical.choose_spec h) hxy).mp rfl
  have hrel_of_f (x y : Fin 3) (hxy : f x = some y) : rel x y := by
    dsimp only [f] at hxy
    split at hxy
    · rename_i h
      have hy : Classical.choose h = y := Option.some.inj hxy
      rw [← hy]
      exact Classical.choose_spec h
    · simp at hxy
  have hinj : ∀ x y z : Fin 3, f x = some z → f y = some z → x = y := by
    intro x y z hx hy
    exact (hrel x z y z (hrel_of_f x z hx) (hrel_of_f y z hy)).mpr rfl
  obtain ⟨g, hg, hext⟩ := extend_three_partial f hinj
  have hg' : Function.Injective g := fun _ _ h => hg _ _ h
  let e : Equiv.Perm (Fin 3) := Equiv.ofBijective g ⟨hg', Finite.surjective_of_injective hg'⟩
  refine ⟨e, ?_⟩
  intro i v
  by_cases h : (S i).card = 1 ∨ (S i).card = 2
  · obtain ⟨x, hx⟩ := represents_exists (S i) h
    have hT : (T i).card = 1 ∨ (T i).card = 2 := by rwa [← hcard i]
    obtain ⟨y, hy⟩ := represents_exists (T i) hT
    have he : e x = y := hext x y (hf_of_rel x y ⟨i, hx, hy⟩)
    rcases hx with ⟨hS, hS'⟩ | ⟨hS, hS'⟩ <;>
      rcases hy with ⟨hT, hT'⟩ | ⟨hT, hT'⟩
    · rw [hS', hT', ← he]
      simp
    · have hEq := hcard i
      omega
    · have hEq := hcard i
      omega
    · rw [hS', hT', ← he]
      simp
  · rcases trivial_subsets_same_card (S i) (T i) (hcard i) h with h' | h' <;>
      rw [h'.1, h'.2] <;> simp

end ThreeVertexSubsets


section GroupWeights

/-- Step 3 of Proposition 2.2: when there are at most three distinct nonempty
sets of singleton neighbours, their weights are determined by the sums of
weights in each pairwise intersection. The proof isolates a group whose set
is maximal among the groups with unequal weights. -/
theorem groupWeights_unique_of_card_le_three
    {U C : Type*} [Fintype U] [DecidableEq U] [DecidableEq C]
    (B : U → Finset C) (hcard : Fintype.card U ≤ 3)
    (hB : ∀ u, (B u).Nonempty) (hinj : Function.Injective B)
    (w w' : U → ℝ)
    (hpair : ∀ b c : C,
      (∑ u : U, if b ∈ B u ∧ c ∈ B u then w u else 0) =
      ∑ u : U, if b ∈ B u ∧ c ∈ B u then w' u else 0) :
    w = w' := by
  classical
  by_contra hne
  have hne' : ∃ u, w u ≠ w' u := by
    by_contra hn
    push_neg at hn
    exact hne (funext hn)
  let D : Finset U := Finset.univ.filter (fun u => w u ≠ w' u)
  have hD : D.Nonempty := by
    obtain ⟨u, hu⟩ := hne'
    exact ⟨u, by simp [D, hu]⟩
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image D (fun u => (B u).card) hD
  let R := D.erase v
  have hR : R.card ≤ 2 := by
    have hDcard : D.card ≤ Fintype.card U := D.card_le_univ
    have he := Finset.card_erase_add_one hv
    change R.card + 1 = D.card at he
    omega
  have hwitness (u : U) (hu : u ∈ R) : ∃ b ∈ B v, b ∉ B u := by
    have h₁ := Finset.mem_erase.mp hu
    by_contra hn
    push_neg at hn
    have heq : B v = B u := Finset.eq_of_subset_of_card_le hn (hmax u h₁.2)
    exact h₁.1 (hinj heq).symm
  obtain ⟨a, ha⟩ := hB v
  have hw : ∃ b c : C, b ∈ B v ∧ c ∈ B v ∧
      ∀ u ∈ R, ¬ (b ∈ B u ∧ c ∈ B u) := by
    have hcases : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have hR0 := Finset.card_eq_zero.mp h0
      exact ⟨a, a, ha, ha, by simp [hR0]⟩
    · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
      obtain ⟨b, hb, hbu⟩ := hwitness u (by rw [hu]; simp)
      refine ⟨b, b, hb, hb, ?_⟩
      intro u' hu'
      have he : u' = u := by simpa [hu] using hu'
      subst u'
      exact fun h => hbu h.1
    · obtain ⟨u, u', _, hu⟩ := Finset.card_eq_two.mp h2
      obtain ⟨b, hb, hbu⟩ := hwitness u (by rw [hu]; simp)
      obtain ⟨c, hc, hcu⟩ := hwitness u' (by rw [hu]; simp)
      refine ⟨b, c, hb, hc, ?_⟩
      intro z hz
      simp only [hu, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact fun h => hbu h.1
      · exact fun h => hcu h.2
  obtain ⟨b, c, hb, hc, hbc⟩ := hw
  have hz : (∑ u : U, if b ∈ B u ∧ c ∈ B u then w u - w' u else 0) = 0 := by
    calc
      _ = (∑ u : U, if b ∈ B u ∧ c ∈ B u then w u else 0) -
          (∑ u : U, if b ∈ B u ∧ c ∈ B u then w' u else 0) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro u _
        by_cases h : b ∈ B u ∧ c ∈ B u <;> simp [h]
      _ = 0 := sub_eq_zero.mpr (hpair b c)
  have hsingle : (∑ u : U, if b ∈ B u ∧ c ∈ B u then w u - w' u else 0) =
      w v - w' v := by
    calc
      _ = (if b ∈ B v ∧ c ∈ B v then w v - w' v else 0) := by
        apply Finset.sum_eq_single v
        · intro u _ huv
          by_cases hu : u ∈ D
          · have huR : u ∈ R := Finset.mem_erase.mpr ⟨huv, hu⟩
            exact if_neg (hbc u huR)
          · have he : w u = w' u := by simpa [D] using hu
            simp [he]
        · intro hv'
          exact (hv' (Finset.mem_univ v)).elim
      _ = _ := if_pos ⟨hb, hc⟩
  have hv' : w v ≠ w' v := (Finset.mem_filter.mp hv).2
  exact hv' (sub_eq_zero.mp (hsingle.symm.trans hz))

end GroupWeights

section RankOneCounts

/-- If every vertex has a neighbour colour appearing exactly once, equality
of the normalized neighbour-count vectors forces equality of the degrees
and of the unnormalized neighbour-count vectors. -/
theorem degree_and_counts_eq_of_normalized_counts
    {U C : Type*} (d : U → ℕ) (counts : U → C → ℕ)
    (hd : ∀ u, 0 < d u) (hone : ∀ u, ∃ b, counts u b = 1)
    (h : ∀ u v b, (counts u b : ℝ) / (d u : ℝ) =
      (counts v b : ℝ) / (d v : ℝ)) :
    ∀ u v, d u = d v ∧ counts u = counts v := by
  have hle (u v : U) : d u ≤ d v := by
    obtain ⟨b, hb⟩ := hone u
    have hdu : (d u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hd u))
    have hdv : (d v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hd v))
    have hcross : (d v : ℝ) = (counts v b : ℝ) * (d u : ℝ) := by
      simpa [hb] using (div_eq_div_iff hdu hdv).mp (h u v b)
    have hn : d v = counts v b * d u := by exact_mod_cast hcross
    have hpos : 1 ≤ counts v b := by
      by_contra hn'
      have hz : counts v b = 0 := by omega
      rw [hz, zero_mul] at hn
      exact (Nat.ne_of_gt (hd v)) hn
    calc
      d u = 1 * d u := by simp
      _ ≤ counts v b * d u := Nat.mul_le_mul_right _ hpos
      _ = d v := hn.symm
  intro u v
  have he := le_antisymm (hle u v) (hle v u)
  refine ⟨he, ?_⟩
  funext b
  have hdv : (d v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hd v))
  have hb := h u v b
  rw [he] at hb
  have hcross := (div_eq_div_iff hdv hdv).mp hb
  have heq : (counts u b : ℝ) = (counts v b : ℝ) :=
    mul_right_cancel₀ hdv hcross
  exact_mod_cast heq

/-- A finite vector of counts with one entry equal to one has gcd one;
after multiplying by the colour-class size the gcd is that size. -/
theorem gcd_scaled_counts_of_one {C : Type*} [Fintype C]
    (k : ℕ) (f : C → ℕ) (h : ∃ b, f b = 1) :
    (Finset.univ : Finset C).gcd (fun b => k * f b) = k := by
  obtain ⟨b, hb⟩ := h
  apply Nat.dvd_antisymm
  · have hh := Finset.gcd_dvd (s := (Finset.univ : Finset C))
      (f := fun c => k * f c) (Finset.mem_univ b)
    simpa [hb] using hh
  · exact Finset.dvd_gcd (fun c _ => ⟨f c, rfl⟩)

/-- The gcd test in Step 1 of Proposition 2.2. If the weighted Gram matrix
has rank one and each vertex has a neighbour colour with count one,
the gcd of the aggregate neighbour counts is the colour-class size. -/
theorem gcd_aggregate_counts_of_rank_one
    {U C : Type*} [Fintype U] [Fintype C] [Nonempty U]
    (d : U → ℕ) (counts : U → C → ℕ)
    (hd : ∀ u, 0 < d u)
    (hsum : ∀ u, ∑ b, counts u b = d u)
    (hone : ∀ u, ∃ b, counts u b = 1)
    (hrank : (weightedGramMatrix (fun u => (d u : ℝ))
      (fun u b => (counts u b : ℝ) / (d u : ℝ))).rank = 1) :
    (Finset.univ : Finset C).gcd (fun b => ∑ u, counts u b) = Fintype.card U := by
  classical
  have hd' (u : U) : 0 < (d u : ℝ) := Nat.cast_pos.mpr (hd u)
  have hq (u : U) : (∑ b : C, (counts u b : ℝ) / (d u : ℝ)) = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, hsum u, div_self (ne_of_gt (hd' u))]
  have he := (weightedGramMatrix_rank_eq_one_iff
    (fun u => (d u : ℝ)) (fun u b => (counts u b : ℝ) / (d u : ℝ)) hd' hq).mp hrank
  have hcounts := degree_and_counts_eq_of_normalized_counts d counts hd hone
    (fun u v b => congrFun (he u v) b)
  obtain ⟨u₀⟩ := ‹Nonempty U›
  have htotal (b : C) : (∑ u : U, counts u b) = Fintype.card U * counts u₀ b := by
    calc
      _ = ∑ _u : U, counts u₀ b := Finset.sum_congr rfl
        (fun u _ => congrFun (hcounts u u₀).2 b)
      _ = _ := by simp [nsmul_eq_mul]
  rw [Finset.gcd_congr rfl (fun b _ => htotal b)]
  exact gcd_scaled_counts_of_one _ _ (hone u₀)

end RankOneCounts

end GraphReconstruction
