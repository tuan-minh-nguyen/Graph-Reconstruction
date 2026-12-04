module

public import GraphReconstruction.ColouringWitnesses
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# The collision estimates in Lemma 2.1(ii)--(iii)

We count colourings after prescribing the colour of one vertex from the
colour of another. We then apply this count to the two-witness estimate
and to the pairs of leaves with a common neighbour. The estimates are
unconditional; no conditioning on a null event is required.
-/

@[expose] public section

open scoped BigOperators

namespace GraphReconstruction

variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty C] [DecidableEq V]

/-- An event that does not depend on the colour at x. -/
def independentOfColourAt (A : Set (V → C)) (x : V) : Prop :=
  ∀ ξ η : V → C, (∀ z, z ≠ x → ξ z = η z) → (ξ ∈ A ↔ η ∈ A)

private noncomputable def prescribeColourEquiv
    (A : Set (V → C)) (x y : V) (hxy : x ≠ y)
    (hA : independentOfColourAt A x) :
    A ≃ ({ξ : V → C // ξ ∈ A ∧ ξ x = ξ y} × C) := by
  classical
  have hupdate (ξ : V → C) (c : C) :
      ξ ∈ A ↔ Function.update ξ x c ∈ A :=
    hA ξ (Function.update ξ x c) (fun z hz => (Function.update_of_ne hz c ξ).symm)
  refine
    { toFun := fun ξ => (⟨Function.update ξ.val x (ξ.val y), ?_⟩, ξ.val x)
      invFun := fun q => ⟨Function.update q.1.val x q.2, (hupdate _ _).mp q.1.property.1⟩
      left_inv := ?_
      right_inv := ?_ }
  · exact ⟨(hupdate _ _).mp ξ.property, by
      simp [Function.update_of_ne hxy.symm]⟩
  · intro ξ
    apply Subtype.ext
    funext z
    by_cases hz : z = x
    · subst z
      simp
    · simp [Function.update_of_ne hz]
  · rintro ⟨η, c⟩
    apply Prod.ext
    · apply Subtype.ext
      funext z
      by_cases hz : z = x
      · subst z
        simp [Function.update_of_ne hxy.symm, η.property.2]
      · simp [Function.update_of_ne hz]
    · simp

/-- Prescribing the colour of a fresh vertex divides the probability of
an event independent of that vertex's colour by the number of colours. -/
theorem colouringProbability_prescribe_fresh
    (A : Set (V → C)) (x y : V) (hxy : x ≠ y)
    (hA : independentOfColourAt A x) :
    colouringProbability {ξ : V → C | ξ ∈ A ∧ ξ x = ξ y} =
      colouringProbability A / (Fintype.card C : ℚ) := by
  classical
  have hc : Nat.card A =
      Nat.card {ξ : V → C // ξ ∈ A ∧ ξ x = ξ y} * Fintype.card C := by
    calc
      _ = Nat.card ({ξ : V → C // ξ ∈ A ∧ ξ x = ξ y} × C) :=
        Nat.card_congr (prescribeColourEquiv A x y hxy hA)
      _ = _ := by rw [Nat.card_prod, Nat.card_eq_fintype_card (α := C)]
  have hm : (Fintype.card C : ℚ) ≠ 0 := by positivity
  have hn : (Nat.card (V → C) : ℚ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    positivity
  unfold colouringProbability
  rw [hc, Nat.cast_mul]
  field_simp [hm, hn]

/-- The probability of agreement at two distinct vertices. -/
theorem colouringProbability_equal_pair (u v : V) (huv : u ≠ v) :
    colouringProbability {ξ : V → C | ξ u = ξ v} = 1 / (Fintype.card C : ℚ) := by
  have hE : {ξ : V → C | ξ u = ξ v} =
      {ξ : V → C | monochromatic ξ ({u, v} : Finset V)} := by
    ext ξ
    exact (monochromatic_pair_iff ξ u v).symm
  rw [hE, colouringProbability_monochromatic _ ⟨u, by simp⟩]
  simp [huv]

/-- A union bound for two events. -/
theorem colouringProbability_union_le (A B : Set (V → C)) :
    colouringProbability (A ∪ B) ≤ colouringProbability A + colouringProbability B := by
  let E : Fin 2 → Set (V → C) := fun i => if i = 0 then A else B
  have he : A ∪ B = {ξ : V → C | ∃ i ∈ (Finset.univ : Finset (Fin 2)), ξ ∈ E i} := by
    ext ξ
    change (ξ ∈ A ∨ ξ ∈ B) ↔ ∃ i ∈ (Finset.univ : Finset (Fin 2)), ξ ∈ E i
    constructor
    · rintro (ha | hb)
      · exact ⟨0, by simp, by simpa [E] using ha⟩
      · exact ⟨1, by simp, by simpa [E] using hb⟩
    · rintro ⟨i, _, hi⟩
      fin_cases i
      · exact Or.inl (by simpa [E] using hi)
      · exact Or.inr (by simpa [E] using hi)
  rw [he]
  calc
    _ ≤ ∑ i : Fin 2, colouringProbability (E i) :=
      colouringProbability_biUnion_le Finset.univ E
    _ = _ := by rw [Fin.sum_univ_two]; simp [E]

/-- Two prescribed equalities involving a fresh vertex x. -/
theorem colouringProbability_pair_and_match (u v x w : V)
    (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w) :
    colouringProbability {ξ : V → C | ξ u = ξ v ∧ ξ x = ξ w} =
      1 / (Fintype.card C : ℚ) ^ 2 := by
  have hi : independentOfColourAt {ξ : V → C | ξ u = ξ v} x := by
    intro ξ η h
    change (ξ u = ξ v) ↔ (η u = η v)
    rw [h u hxu.symm, h v hxv.symm]
  rw [colouringProbability_prescribe_fresh _ x w hxw hi,
    colouringProbability_equal_pair u v huv]
  field_simp [show (Fintype.card C : ℚ) ≠ 0 by positivity] <;> ring

/-- Three prescribed equalities in which x and then y are fresh vertices. -/
theorem colouringProbability_pair_and_two_matches (u v x y w z : V)
    (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w)
    (hyu : y ≠ u) (hyv : y ≠ v) (hyx : y ≠ x) (hyw : y ≠ w) (hyz : y ≠ z) :
    colouringProbability {ξ : V → C | (ξ u = ξ v ∧ ξ x = ξ w) ∧ ξ y = ξ z} =
      1 / (Fintype.card C : ℚ) ^ 3 := by
  have hi : independentOfColourAt {ξ : V → C | ξ u = ξ v ∧ ξ x = ξ w} y := by
    intro ξ η h
    change (ξ u = ξ v ∧ ξ x = ξ w) ↔ (η u = η v ∧ η x = η w)
    rw [h u hyu.symm, h v hyv.symm, h x hyx.symm, h w hyw.symm]
  rw [colouringProbability_prescribe_fresh _ y z hyz hi,
    colouringProbability_pair_and_match u v x w huv hxu hxv hxw]
  field_simp [show (Fintype.card C : ℚ) ≠ 0 by positivity] <;> ring

theorem not_singletonColourAt_iff (ξ : V → C) (x : V) :
    ¬ singletonColourAt ξ x ↔ ∃ w : V, w ≠ x ∧ ξ w = ξ x := by
  classical
  unfold singletonColourAt
  push_neg
  simp only [and_comm]

/-- A fixed vertex fails to have a singleton colour with probability at most n/m. -/
theorem colouringProbability_nonsingletonAt_le (x : V) :
    colouringProbability {ξ : V → C | ¬ singletonColourAt ξ x} ≤
      (Fintype.card V : ℚ) / (Fintype.card C : ℚ) := by
  classical
  let I := (Finset.univ : Finset V).erase x
  let E : V → Set (V → C) := fun w => {ξ | ξ w = ξ x}
  have he : {ξ : V → C | ¬ singletonColourAt ξ x} =
      {ξ : V → C | ∃ w ∈ I, ξ ∈ E w} := by
    ext ξ
    simp [not_singletonColourAt_iff, I, E]
  calc
    _ = colouringProbability {ξ : V → C | ∃ w ∈ I, ξ ∈ E w} := by rw [he]
    _ ≤ ∑ w ∈ I, colouringProbability (E w) := colouringProbability_biUnion_le I E
    _ = ∑ _w ∈ I, 1 / (Fintype.card C : ℚ) := by
      apply Finset.sum_congr rfl
      intro w hw
      exact colouringProbability_equal_pair w x (Finset.mem_erase.mp hw).1
    _ = (I.card : ℚ) / (Fintype.card C : ℚ) := by simp [div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr I.card_le_univ) (by positivity)

/-- A monochromatic pair and a nonsingleton colour at an outside vertex.
This bound also holds when the outside vertex's match belongs to the pair. -/
theorem colouringProbability_pair_and_nonsingleton_le (u v x : V)
    (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) :
    colouringProbability {ξ : V → C | ξ u = ξ v ∧ ¬ singletonColourAt ξ x} ≤
      (Fintype.card V : ℚ) / (Fintype.card C : ℚ) ^ 2 := by
  classical
  let I := (Finset.univ : Finset V).erase x
  let E : V → Set (V → C) := fun w => {ξ | ξ u = ξ v ∧ ξ x = ξ w}
  have he : {ξ : V → C | ξ u = ξ v ∧ ¬ singletonColourAt ξ x} =
      {ξ : V → C | ∃ w ∈ I, ξ ∈ E w} := by
    ext ξ
    simp only [Set.mem_setOf_eq, not_singletonColourAt_iff, I,
      Finset.mem_erase, Finset.mem_univ, and_true, E]
    constructor
    · rintro ⟨h, w, hw, hw'⟩
      exact ⟨w, hw, h, hw'.symm⟩
    · rintro ⟨w, hw, h, hw'⟩
      exact ⟨h, w, hw, hw'.symm⟩
  calc
    _ = colouringProbability {ξ : V → C | ∃ w ∈ I, ξ ∈ E w} := by rw [he]
    _ ≤ ∑ w ∈ I, colouringProbability (E w) := colouringProbability_biUnion_le I E
    _ = ∑ _w ∈ I, 1 / (Fintype.card C : ℚ) ^ 2 := by
      apply Finset.sum_congr rfl
      intro w hw
      exact colouringProbability_pair_and_match u v x w huv hxu hxv
        (Finset.mem_erase.mp hw).1.symm
    _ = (I.card : ℚ) / (Fintype.card C : ℚ) ^ 2 := by simp [div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr I.card_le_univ) (by positivity)

/-- The unconditional two-witness estimate corresponding to (2.1) in the
manuscript. It is valid for all four distinct prescribed vertices. -/
theorem colouringProbability_pair_and_two_nonsingletons_le (u v x y : V)
    (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v)
    (hyu : y ≠ u) (hyv : y ≠ v) (hxy : x ≠ y) :
    colouringProbability {ξ : V → C | ξ u = ξ v ∧
      ¬ singletonColourAt ξ x ∧ ¬ singletonColourAt ξ y} ≤
        1 / (Fintype.card C : ℚ) ^ 2 +
          (Fintype.card V : ℚ) ^ 2 / (Fintype.card C : ℚ) ^ 3 := by
  classical
  let A : Set (V → C) := {ξ | ξ u = ξ v ∧ ξ x = ξ y}
  let I : Finset (V × V) := Finset.univ.filter (fun q =>
    q.1 ≠ x ∧ q.1 ≠ y ∧ q.2 ≠ x ∧ q.2 ≠ y)
  let E : V × V → Set (V → C) := fun q =>
    {ξ | (ξ u = ξ v ∧ ξ x = ξ q.1) ∧ ξ y = ξ q.2}
  let B : Set (V → C) := {ξ | ∃ q ∈ I, ξ ∈ E q}
  have hsub : {ξ : V → C | ξ u = ξ v ∧
      ¬ singletonColourAt ξ x ∧ ¬ singletonColourAt ξ y} ⊆ A ∪ B := by
    intro ξ h
    obtain ⟨hu, hx, hy⟩ := h
    by_cases he : ξ x = ξ y
    · exact Or.inl ⟨hu, he⟩
    · obtain ⟨w, hwx, hw⟩ := (not_singletonColourAt_iff ξ x).mp hx
      obtain ⟨z, hzy, hz⟩ := (not_singletonColourAt_iff ξ y).mp hy
      have hwy : w ≠ y := fun h => he (h ▸ hw).symm
      have hzx : z ≠ x := fun h => he (h ▸ hz)
      exact Or.inr ⟨(w, z), by simp [I, hwx, hwy, hzx, hzy], ⟨hu, hw.symm⟩, hz.symm⟩
  have hA : colouringProbability A = 1 / (Fintype.card C : ℚ) ^ 2 :=
    colouringProbability_pair_and_match u v x y huv hxu hxv hxy
  have hB : colouringProbability B ≤
      (Fintype.card V : ℚ) ^ 2 / (Fintype.card C : ℚ) ^ 3 := by
    calc
      _ ≤ ∑ q ∈ I, colouringProbability (E q) := colouringProbability_biUnion_le I E
      _ = ∑ _q ∈ I, 1 / (Fintype.card C : ℚ) ^ 3 := by
        apply Finset.sum_congr rfl
        intro q hq
        obtain ⟨h1, h2, _, h4⟩ := (Finset.mem_filter.mp hq).2
        exact colouringProbability_pair_and_two_matches u v x y q.1 q.2 huv hxu hxv
          h1.symm hyu hyv hxy.symm h2.symm h4.symm
      _ = (I.card : ℚ) / (Fintype.card C : ℚ) ^ 3 := by simp [div_eq_mul_inv]
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hc : I.card ≤ Fintype.card V * Fintype.card V := by
          simpa only [Fintype.card_prod] using I.card_le_univ
        exact_mod_cast (show I.card ≤ (Fintype.card V) ^ 2 by simpa [pow_two] using hc)
  exact (colouringProbability_mono_event hsub).trans
    ((colouringProbability_union_le A B).trans (add_le_add hA.le hB))

/-- A collision among a specified set of vertices, with a nonsingleton
colour at a vertex outside that set. -/
def badCommonNeighbour (L : Finset V) (x : V) (ξ : V → C) : Prop :=
  ¬ singletonColourAt ξ x ∧ ∃ u ∈ L, ∃ v ∈ L, u ≠ v ∧ ξ u = ξ v

theorem colouringProbability_badCommonNeighbour_le (L : Finset V) (x : V)
    (hx : x ∉ L) :
    colouringProbability {ξ : V → C | badCommonNeighbour L x ξ} ≤
      (Fintype.card V : ℚ) * (L.card : ℚ) ^ 2 / (Fintype.card C : ℚ) ^ 2 := by
  classical
  let I := (L ×ˢ L).filter (fun q => q.1 ≠ q.2)
  let E : V × V → Set (V → C) := fun q =>
    {ξ | ξ q.1 = ξ q.2 ∧ ¬ singletonColourAt ξ x}
  have hsub : {ξ : V → C | badCommonNeighbour L x ξ} ⊆
      {ξ : V → C | ∃ q ∈ I, ξ ∈ E q} := by
    intro ξ h
    obtain ⟨hns, u, hu, v, hv, huv, he⟩ := h
    exact ⟨(u, v), by simp [I, hu, hv, huv], he, hns⟩
  calc
    _ ≤ colouringProbability {ξ : V → C | ∃ q ∈ I, ξ ∈ E q} :=
      colouringProbability_mono_event hsub
    _ ≤ ∑ q ∈ I, colouringProbability (E q) := colouringProbability_biUnion_le I E
    _ ≤ ∑ _q ∈ I, (Fintype.card V : ℚ) / (Fintype.card C : ℚ) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hqmem, hne⟩ := Finset.mem_filter.mp hq
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hqmem
      have hx1 : x ≠ q.1 := fun h => hx (h.symm ▸ h1)
      have hx2 : x ≠ q.2 := fun h => hx (h.symm ▸ h2)
      exact colouringProbability_pair_and_nonsingleton_le q.1 q.2 x hne hx1 hx2
    _ = (I.card : ℚ) * ((Fintype.card V : ℚ) / (Fintype.card C : ℚ) ^ 2) := by
      simp [nsmul_eq_mul]
    _ ≤ _ := by
      have hc : I.card ≤ L.card * L.card := by
        simpa only [Finset.card_product] using
          (Finset.card_filter_le (L ×ˢ L) (fun q => q.1 ≠ q.2))
      have hc' : (I.card : ℚ) ≤ (L.card : ℚ) ^ 2 := by
        exact_mod_cast (show I.card ≤ L.card ^ 2 by simpa [pow_two] using hc)
      calc
        _ ≤ (L.card : ℚ) ^ 2 * ((Fintype.card V : ℚ) / (Fintype.card C : ℚ) ^ 2) :=
          mul_le_mul_of_nonneg_right hc' (by positivity)
        _ = _ := by ring

private theorem min_leaf_bound {p n l m : ℝ} (hn : 0 ≤ n) (hl : 0 ≤ l)
    (hm : 0 < m) (h1 : p ≤ n / m) (h2 : p ≤ n * l ^ 2 / m ^ 2) :
    p ≤ n * l / (m * Real.sqrt m) := by
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have hs2 : (Real.sqrt m) ^ 2 = m := Real.sq_sqrt hm.le
  by_cases h : l ≤ Real.sqrt m
  · apply h2.trans
    apply (div_le_div_iff₀ (sq_pos_of_pos hm) (mul_pos hm hs)).2
    have hls : l * Real.sqrt m ≤ m := by
      have hh := mul_le_mul_of_nonneg_right h hs.le
      nlinarith only [hh, hs2]
    have hh := mul_le_mul_of_nonneg_left hls (show 0 ≤ n * l * m by positivity)
    nlinarith only [hh]
  · apply h1.trans
    apply (div_le_div_iff₀ hm (mul_pos hm hs)).2
    have hh := mul_le_mul_of_nonneg_left (le_of_not_ge h)
      (show 0 ≤ n * m by positivity)
    nlinarith only [hh]

/-- Summable estimate for a common-neighbour collision, using the smaller
of the two elementary bounds. -/
theorem colouringProbability_badCommonNeighbour_real_le (L : Finset V) (x : V)
    (hx : x ∉ L) :
    (colouringProbability {ξ : V → C | badCommonNeighbour L x ξ} : ℝ) ≤
      (Fintype.card V : ℝ) * (L.card : ℝ) /
        ((Fintype.card C : ℝ) * Real.sqrt (Fintype.card C : ℝ)) := by
  have h1 : colouringProbability {ξ : V → C | badCommonNeighbour L x ξ} ≤
      (Fintype.card V : ℚ) / (Fintype.card C : ℚ) :=
    (colouringProbability_mono_event (fun _ h => h.1)).trans
      (colouringProbability_nonsingletonAt_le x)
  have h2 := colouringProbability_badCommonNeighbour_le L x hx
  apply min_leaf_bound (by positivity) (by positivity) (by positivity)
  · exact_mod_cast h1
  · exact_mod_cast h2

/-- All common-neighbour leaf collisions satisfy the n²/m^(3/2) bound.
The only required combinatorial property is that each leaf belongs to at
most one of the sets L x. -/
theorem colouringProbability_exists_badCommonNeighbour_le
    (L : V → Finset V) (hout : ∀ x, x ∉ L x)
    (hdis : ∀ x y : V, x ≠ y → Disjoint (L x) (L y)) :
    (colouringProbability {ξ : V → C | ∃ x, badCommonNeighbour (L x) x ξ} : ℝ) ≤
      (Fintype.card V : ℝ) ^ 2 / (Fintype.card C : ℝ) ^ (3 / 2 : ℝ) := by
  classical
  have hcard : (∑ x : V, (L x).card) ≤ Fintype.card V := by
    have hc : ((Finset.univ : Finset V).biUnion L).card = ∑ x : V, (L x).card :=
      Finset.card_biUnion (fun x _ y _ h => hdis x y h)
    rw [← hc]
    exact Finset.card_le_univ _
  have hcard' : (∑ x : V, ((L x).card : ℝ)) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast hcard
  have hm : 0 < (Fintype.card C : ℝ) := by positivity
  have hden : (Fintype.card C : ℝ) * Real.sqrt (Fintype.card C : ℝ) =
      (Fintype.card C : ℝ) ^ (3 / 2 : ℝ) := by
    calc
      _ = (Fintype.card C : ℝ) ^ (1 : ℝ) *
          (Fintype.card C : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = _ := by rw [← Real.rpow_add hm]; norm_num
  have hu : colouringProbability {ξ : V → C | ∃ x, badCommonNeighbour (L x) x ξ} ≤
      ∑ x : V, colouringProbability {ξ : V → C | badCommonNeighbour (L x) x ξ} := by
    simpa using colouringProbability_biUnion_le (Finset.univ : Finset V)
      (fun x => {ξ : V → C | badCommonNeighbour (L x) x ξ})
  calc
    _ ≤ ∑ x : V, (colouringProbability
        {ξ : V → C | badCommonNeighbour (L x) x ξ} : ℝ) := by exact_mod_cast hu
    _ ≤ ∑ x : V, (Fintype.card V : ℝ) * ((L x).card : ℝ) /
        ((Fintype.card C : ℝ) * Real.sqrt (Fintype.card C : ℝ)) :=
      Finset.sum_le_sum (fun x _ => colouringProbability_badCommonNeighbour_real_le
        (L x) x (hout x))
    _ = (Fintype.card V : ℝ) * (∑ x : V, ((L x).card : ℝ)) /
        ((Fintype.card C : ℝ) * Real.sqrt (Fintype.card C : ℝ)) := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
    _ ≤ _ := by
      rw [← hden, pow_two]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcard' (by positivity)) (by positivity)

/-- The sets of leaves adjacent to each vertex of the graph. -/
noncomputable def leavesAt (G : SimpleGraph V) (x : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => G.Adj x v ∧ ∀ w, G.Adj v w → w = x)

theorem leavesAt_disjoint (G : SimpleGraph V) {x y : V} (hxy : x ≠ y) :
    Disjoint (leavesAt G x) (leavesAt G y) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hvx hvy
  have hx := (Finset.mem_filter.mp hvx).2
  have hy := (Finset.mem_filter.mp hvy).2
  exact hxy (hx.2 y hy.1.symm).symm

theorem not_mem_leavesAt (G : SimpleGraph V) (x : V) : x ∉ leavesAt G x := by
  classical
  intro hx
  exact G.loopless.irrefl x (Finset.mem_filter.mp hx).2.1

/-- The common-neighbour leaf case of condition (iii) of Lemma 2.1. -/
theorem colouringProbability_badLeafCollision_le (G : SimpleGraph V) :
    (colouringProbability {ξ : V → C | ∃ x, badCommonNeighbour (leavesAt G x) x ξ} : ℝ) ≤
      (Fintype.card V : ℝ) ^ 2 / (Fintype.card C : ℝ) ^ (3 / 2 : ℝ) :=
  colouringProbability_exists_badCommonNeighbour_le (leavesAt G)
    (not_mem_leavesAt G) (fun _ _ h => leavesAt_disjoint G h)


/-- Three distinct vertices all have nonsingleton colours. If two of
their colours agree, we use the pair-and-match estimate. Otherwise, the
three matches may all be chosen outside the three specified vertices. -/
theorem colouringProbability_three_nonsingletons_le (a b c : V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    colouringProbability {ξ : V → C | ¬ singletonColourAt ξ a ∧
      ¬ singletonColourAt ξ b ∧ ¬ singletonColourAt ξ c} ≤
        3 * (Fintype.card V : ℚ) / (Fintype.card C : ℚ) ^ 2 +
          (Fintype.card V : ℚ) ^ 3 / (Fintype.card C : ℚ) ^ 3 := by
  classical
  let A : Set (V → C) := {ξ | ξ a = ξ b ∧ ¬ singletonColourAt ξ c}
  let B : Set (V → C) := {ξ | ξ a = ξ c ∧ ¬ singletonColourAt ξ b}
  let D : Set (V → C) := {ξ | ξ b = ξ c ∧ ¬ singletonColourAt ξ a}
  let I : Finset (V × V × V) := Finset.univ.filter (fun q =>
    q.1 ∉ ({a,b,c} : Finset V) ∧ q.2.1 ∉ ({a,b,c} : Finset V) ∧
      q.2.2 ∉ ({a,b,c} : Finset V))
  let E : V × V × V → Set (V → C) := fun q =>
    {ξ | (ξ a = ξ q.1 ∧ ξ b = ξ q.2.1) ∧ ξ c = ξ q.2.2}
  let F : Set (V → C) := {ξ | ∃ q ∈ I, ξ ∈ E q}
  have hsub : {ξ : V → C | ¬ singletonColourAt ξ a ∧
      ¬ singletonColourAt ξ b ∧ ¬ singletonColourAt ξ c} ⊆ ((A ∪ B) ∪ D) ∪ F := by
    intro ξ h
    obtain ⟨ha, hb, hc⟩ := h
    by_cases h1 : ξ a = ξ b
    · exact Or.inl (Or.inl (Or.inl ⟨h1, hc⟩))
    by_cases h2 : ξ a = ξ c
    · exact Or.inl (Or.inl (Or.inr ⟨h2, hb⟩))
    by_cases h3 : ξ b = ξ c
    · exact Or.inl (Or.inr ⟨h3, ha⟩)
    obtain ⟨x, hxa, hx⟩ := (not_singletonColourAt_iff ξ a).mp ha
    obtain ⟨y, hyb, hy⟩ := (not_singletonColourAt_iff ξ b).mp hb
    obtain ⟨z, hzc, hz⟩ := (not_singletonColourAt_iff ξ c).mp hc
    have hxb : x ≠ b := fun h => h1 (h ▸ hx).symm
    have hxc : x ≠ c := fun h => h2 (h ▸ hx).symm
    have hya : y ≠ a := fun h => h1 (h ▸ hy)
    have hyc : y ≠ c := fun h => h3 (h ▸ hy).symm
    have hza : z ≠ a := fun h => h2 (h ▸ hz)
    have hzb : z ≠ b := fun h => h3 (h ▸ hz)
    exact Or.inr ⟨(x,y,z), by simp [I, hxa, hxb, hxc, hya, hyb, hyc, hza, hzb, hzc],
      ⟨hx.symm, hy.symm⟩, hz.symm⟩
  have hA := colouringProbability_pair_and_nonsingleton_le a b c hab hac.symm hbc.symm
  have hB := colouringProbability_pair_and_nonsingleton_le a c b hac hab.symm hbc
  have hD := colouringProbability_pair_and_nonsingleton_le b c a hbc hab hac
  have hF : colouringProbability F ≤ (Fintype.card V : ℚ) ^ 3 /
      (Fintype.card C : ℚ) ^ 3 := by
    calc
      _ ≤ ∑ q ∈ I, colouringProbability (E q) := colouringProbability_biUnion_le I E
      _ = ∑ _q ∈ I, 1 / (Fintype.card C : ℚ) ^ 3 := by
        apply Finset.sum_congr rfl
        intro q hq
        obtain ⟨hx, hy, hz⟩ := (Finset.mem_filter.mp hq).2
        have hx' : q.1 ≠ a ∧ q.1 ≠ b ∧ q.1 ≠ c := by simpa using hx
        have hy' : q.2.1 ≠ a ∧ q.2.1 ≠ b ∧ q.2.1 ≠ c := by simpa using hy
        have hz' : q.2.2 ≠ a ∧ q.2.2 ≠ b ∧ q.2.2 ≠ c := by simpa using hz
        exact colouringProbability_pair_and_two_matches a q.1 b c q.2.1 q.2.2
          hx'.1.symm hab.symm hx'.2.1.symm hy'.2.1.symm hac.symm hx'.2.2.symm
          hbc.symm hy'.2.2.symm hz'.2.2.symm
      _ = (I.card : ℚ) / (Fintype.card C : ℚ) ^ 3 := by simp [div_eq_mul_inv]
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h := I.card_le_univ
        simp only [Fintype.card_prod] at h
        exact_mod_cast (show I.card ≤ (Fintype.card V) ^ 3 by simpa [pow_succ, mul_assoc] using h)
  have hAB : colouringProbability (A ∪ B) ≤
      2 * (Fintype.card V : ℚ) / (Fintype.card C : ℚ) ^ 2 := by
    have h := colouringProbability_union_le A B
    change colouringProbability A ≤ _ at hA
    change colouringProbability B ≤ _ at hB
    linarith
  have hABD : colouringProbability ((A ∪ B) ∪ D) ≤
      3 * (Fintype.card V : ℚ) / (Fintype.card C : ℚ) ^ 2 := by
    have h := colouringProbability_union_le (A ∪ B) D
    change colouringProbability D ≤ _ at hD
    linarith
  exact (colouringProbability_mono_event hsub).trans
    ((colouringProbability_union_le ((A ∪ B) ∪ D) F).trans (add_le_add hABD hF))

/-- A colour occurs at exactly one vertex of the prescribed set. -/
def hasUniqueColourIn (N : Finset V) (ξ : V → C) : Prop :=
  ∃ w ∈ N, ∀ z ∈ N, ξ z = ξ w → z = w

/-- The local estimate in condition (ii), including degrees one and two. -/
theorem colouringProbability_noUniqueColour_le (N : Finset V) (hN : N.Nonempty) :
    colouringProbability {ξ : V → C | ¬ hasUniqueColourIn N ξ} ≤
      1 / (Fintype.card C : ℚ) +
        3 * (Fintype.card V : ℚ) / (Fintype.card C : ℚ) ^ 2 +
        (Fintype.card V : ℚ) ^ 3 / (Fintype.card C : ℚ) ^ 3 := by
  classical
  have hn := Finset.card_pos.mpr hN
  by_cases h1 : N.card = 1
  · obtain ⟨w, he⟩ := Finset.card_eq_one.mp h1
    have hempty : {ξ : V → C | ¬ hasUniqueColourIn N ξ} = ∅ := by
      ext ξ
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false]
      have h : hasUniqueColourIn N ξ := by
        refine ⟨w, by simp [he], ?_⟩
        intro z hz _
        simpa [he] using hz
      simp [h]
    rw [hempty]
    simp only [colouringProbability, Nat.card_of_isEmpty, Nat.cast_zero, zero_div]
    positivity
  by_cases h2 : N.card = 2
  · obtain ⟨u,v,huv,he⟩ := Finset.card_eq_two.mp h2
    have hsub : {ξ : V → C | ¬ hasUniqueColourIn N ξ} ⊆ {ξ | ξ u = ξ v} := by
      intro ξ h
      by_contra heq
      apply h
      refine ⟨u, by simp [he], ?_⟩
      intro z hz hz'
      simp only [he, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · rfl
      · exact (heq hz'.symm).elim
    calc
      _ ≤ colouringProbability {ξ : V → C | ξ u = ξ v} :=
        colouringProbability_mono_event hsub
      _ = 1 / (Fintype.card C : ℚ) := colouringProbability_equal_pair u v huv
      _ ≤ _ := by
        have hA : 0 ≤ 3 * (Fintype.card V : ℚ) / (Fintype.card C : ℚ) ^ 2 := by positivity
        have hB : 0 ≤ (Fintype.card V : ℚ) ^ 3 / (Fintype.card C : ℚ) ^ 3 := by positivity
        linarith
  · obtain ⟨T,hT,hc⟩ := Finset.exists_subset_card_eq (s := N) (n := 3) (by omega)
    obtain ⟨a,b,c,hab,hac,hbc,he⟩ := Finset.card_eq_three.mp hc
    have ha : a ∈ N := hT (by simp [he])
    have hb : b ∈ N := hT (by simp [he])
    have hc' : c ∈ N := hT (by simp [he])
    have hsub : {ξ : V → C | ¬ hasUniqueColourIn N ξ} ⊆
        {ξ | ¬ singletonColourAt ξ a ∧ ¬ singletonColourAt ξ b ∧
          ¬ singletonColourAt ξ c} := by
      intro ξ h
      have hnonsingleton (w : V) (hw : w ∈ N) : ¬ singletonColourAt ξ w := by
        intro hs
        exact h ⟨w, hw, fun z _ hz => hs z hz⟩
      exact ⟨hnonsingleton a ha, hnonsingleton b hb, hnonsingleton c hc'⟩
    calc
      _ ≤ _ := colouringProbability_mono_event hsub
      _ ≤ 3 * (Fintype.card V : ℚ) / (Fintype.card C : ℚ) ^ 2 +
          (Fintype.card V : ℚ) ^ 3 / (Fintype.card C : ℚ) ^ 3 :=
        colouringProbability_three_nonsingletons_le a b c hab hac hbc
      _ ≤ _ := by
        have h : 0 ≤ 1 / (Fintype.card C : ℚ) := by positivity
        linarith

/-- Union over vertices of the failures of the second assertion of (ii). -/
theorem colouringProbability_exists_noUniqueNeighbourColour_le
    (G : SimpleGraph V) (hG : G.Connected) [Nontrivial V] :
    colouringProbability {ξ : V → C | ∃ v, ¬ hasUniqueColourIn
      (neighboursIn G Finset.univ v) ξ} ≤
      (Fintype.card V : ℚ) / (Fintype.card C : ℚ) +
        3 * (Fintype.card V : ℚ) ^ 2 / (Fintype.card C : ℚ) ^ 2 +
        (Fintype.card V : ℚ) ^ 4 / (Fintype.card C : ℚ) ^ 3 := by
  classical
  let E : V → Set (V → C) := fun v =>
    {ξ | ¬ hasUniqueColourIn (neighboursIn G Finset.univ v) ξ}
  have hu : colouringProbability {ξ : V → C | ∃ v, ¬ hasUniqueColourIn
      (neighboursIn G Finset.univ v) ξ} ≤ ∑ v, colouringProbability (E v) := by
    simpa [E] using colouringProbability_biUnion_le (Finset.univ : Finset V) E
  calc
    _ ≤ _ := hu
    _ ≤ ∑ _v : V, (1 / (Fintype.card C : ℚ) +
        3 * (Fintype.card V : ℚ) / (Fintype.card C : ℚ) ^ 2 +
        (Fintype.card V : ℚ) ^ 3 / (Fintype.card C : ℚ) ^ 3) := by
      apply Finset.sum_le_sum
      intro v _
      obtain ⟨w,hw⟩ := hG.preconnected.exists_adj_of_nontrivial v
      exact colouringProbability_noUniqueColour_le _
        ⟨w, (mem_neighboursIn G Finset.univ v w).mpr ⟨Finset.mem_univ _,hw⟩⟩
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- The first assertion of (ii): a fixed edge suffices for the estimate. -/
theorem colouringProbability_noSingletonEdge_le
    (G : SimpleGraph V) (hG : G.Connected) [Nontrivial V] :
    colouringProbability {ξ : V → C | ¬ ∃ u v, G.Adj u v ∧
      singletonColourAt ξ u ∧ singletonColourAt ξ v} ≤
        2 * (Fintype.card V : ℚ) / (Fintype.card C : ℚ) := by
  classical
  obtain ⟨u⟩ := (show Nonempty V from hG.nonempty)
  obtain ⟨v,hv⟩ := hG.preconnected.exists_adj_of_nontrivial u
  let A : Set (V → C) := {ξ | ¬ singletonColourAt ξ u}
  let B : Set (V → C) := {ξ | ¬ singletonColourAt ξ v}
  have hsub : {ξ : V → C | ¬ ∃ u v, G.Adj u v ∧
      singletonColourAt ξ u ∧ singletonColourAt ξ v} ⊆ A ∪ B := by
    intro ξ h
    by_cases hu : singletonColourAt ξ u
    · exact Or.inr (fun hv' => h ⟨u,v,hv,hu,hv'⟩)
    · exact Or.inl hu
  calc
    _ ≤ colouringProbability (A ∪ B) := colouringProbability_mono_event hsub
    _ ≤ colouringProbability A + colouringProbability B := colouringProbability_union_le A B
    _ ≤ (Fintype.card V : ℚ) / (Fintype.card C : ℚ) +
        (Fintype.card V : ℚ) / (Fintype.card C : ℚ) :=
      add_le_add (colouringProbability_nonsingletonAt_le u)
        (colouringProbability_nonsingletonAt_le v)
    _ = _ := by ring

/-- The large-witness-set estimate in condition (iii), valid both for the
union of the outside neighbour sets and for their symmetric difference. -/
theorem colouringProbability_badWitnessSets_le
    (F : V × V → Finset V)
    (hout : ∀ q z, z ∈ F q → z ≠ q.1 ∧ z ≠ q.2) :
    colouringProbability {ξ : V → C | ∃ u v, u ≠ v ∧ ξ u = ξ v ∧
      2 ≤ (F (u,v)).card ∧ ∀ z ∈ F (u,v), ¬ singletonColourAt ξ z} ≤
        (Fintype.card V : ℚ) ^ 2 / (Fintype.card C : ℚ) ^ 2 +
        (Fintype.card V : ℚ) ^ 4 / (Fintype.card C : ℚ) ^ 3 := by
  classical
  let I : Finset (V × V) := Finset.univ.filter
    (fun q => q.1 ≠ q.2 ∧ 2 ≤ (F q).card)
  have hex (q : V × V) (hq : q ∈ I) :
      ∃ p : V × V, p.1 ∈ F q ∧ p.2 ∈ F q ∧ p.1 ≠ p.2 := by
    obtain ⟨T,hT,hc⟩ := Finset.exists_subset_card_eq ((Finset.mem_filter.mp hq).2.2)
    obtain ⟨x,y,hxy,he⟩ := Finset.card_eq_two.mp hc
    exact ⟨(x,y), hT (by simp [he]), hT (by simp [he]), hxy⟩
  let pick : V × V → V × V := fun q =>
    if h : q ∈ I then Classical.choose (hex q h) else q
  have hpick (q : V × V) (hq : q ∈ I) :
      (pick q).1 ∈ F q ∧ (pick q).2 ∈ F q ∧ (pick q).1 ≠ (pick q).2 := by
    dsimp only [pick]
    rw [dif_pos hq]
    exact Classical.choose_spec (hex q hq)
  let E : V × V → Set (V → C) := fun q =>
    {ξ | ξ q.1 = ξ q.2 ∧ ¬ singletonColourAt ξ (pick q).1 ∧
      ¬ singletonColourAt ξ (pick q).2}
  have hsub : {ξ : V → C | ∃ u v, u ≠ v ∧ ξ u = ξ v ∧
      2 ≤ (F (u,v)).card ∧ ∀ z ∈ F (u,v), ¬ singletonColourAt ξ z} ⊆
        {ξ : V → C | ∃ q ∈ I, ξ ∈ E q} := by
    intro ξ h
    obtain ⟨u,v,huv,he,hcard,hbad⟩ := h
    have hq : (u,v) ∈ I := by simp [I, huv, hcard]
    have hp := hpick (u,v) hq
    exact ⟨(u,v),hq,he,hbad _ hp.1,hbad _ hp.2.1⟩
  calc
    _ ≤ colouringProbability {ξ : V → C | ∃ q ∈ I, ξ ∈ E q} :=
      colouringProbability_mono_event hsub
    _ ≤ ∑ q ∈ I, colouringProbability (E q) := colouringProbability_biUnion_le I E
    _ ≤ ∑ _q ∈ I, (1 / (Fintype.card C : ℚ) ^ 2 +
        (Fintype.card V : ℚ) ^ 2 / (Fintype.card C : ℚ) ^ 3) := by
      apply Finset.sum_le_sum
      intro q hq
      have hp := hpick q hq
      have hx := hout q _ hp.1
      have hy := hout q _ hp.2.1
      exact colouringProbability_pair_and_two_nonsingletons_le q.1 q.2
        (pick q).1 (pick q).2 (Finset.mem_filter.mp hq).2.1
        hx.1 hx.2 hy.1 hy.2 hp.2.2
    _ = (I.card : ℚ) * (1 / (Fintype.card C : ℚ) ^ 2 +
        (Fintype.card V : ℚ) ^ 2 / (Fintype.card C : ℚ) ^ 3) := by
      simp [nsmul_eq_mul]
    _ ≤ _ := by
      have hc := I.card_le_univ
      simp only [Fintype.card_prod] at hc
      have hc' : (I.card : ℚ) ≤ (Fintype.card V : ℚ) ^ 2 := by
        exact_mod_cast (show I.card ≤ (Fintype.card V) ^ 2 by simpa [pow_two] using hc)
      calc
        _ ≤ (Fintype.card V : ℚ) ^ 2 * (1 / (Fintype.card C : ℚ) ^ 2 +
            (Fintype.card V : ℚ) ^ 2 / (Fintype.card C : ℚ) ^ 3) :=
          mul_le_mul_of_nonneg_right hc' (by positivity)
        _ = _ := by ring

/-- A monochromatic edge incident to a vertex of degree at most two.
We sum over the at most two neighbours of each such vertex. -/
theorem colouringProbability_lowDegreeEdge_le (G : SimpleGraph V) :
    colouringProbability {ξ : V → C | ∃ u v, G.Adj u v ∧
      (neighboursIn G Finset.univ u).card ≤ 2 ∧ ξ u = ξ v} ≤
        2 * (Fintype.card V : ℚ) / (Fintype.card C : ℚ) := by
  classical
  let I := (Finset.univ : Finset V).filter
    (fun u => (neighboursIn G Finset.univ u).card ≤ 2)
  let E : V → Set (V → C) := fun u =>
    {ξ | ∃ v ∈ neighboursIn G Finset.univ u, ξ u = ξ v}
  have hsub : {ξ : V → C | ∃ u v, G.Adj u v ∧
      (neighboursIn G Finset.univ u).card ≤ 2 ∧ ξ u = ξ v} ⊆
      {ξ : V → C | ∃ u ∈ I, ξ ∈ E u} := by
    intro ξ h
    obtain ⟨u,v,hav,hc,he⟩ := h
    exact ⟨u,by simp [I,hc],v,(mem_neighboursIn G Finset.univ u v).mpr
      ⟨Finset.mem_univ _,hav⟩,he⟩
  have hbound (u : V) (hu : u ∈ I) :
      colouringProbability (E u) ≤ 2 / (Fintype.card C : ℚ) := by
    calc
      _ ≤ ∑ v ∈ neighboursIn G Finset.univ u,
          colouringProbability {ξ : V → C | ξ u = ξ v} :=
        colouringProbability_biUnion_le _ _
      _ = ∑ _v ∈ neighboursIn G Finset.univ u, 1 / (Fintype.card C : ℚ) := by
        apply Finset.sum_congr rfl
        intro v hv
        have ha := (mem_neighboursIn G Finset.univ u v).mp hv |>.2
        exact colouringProbability_equal_pair u v (fun h => G.loopless.irrefl u (h.symm ▸ ha))
      _ = ((neighboursIn G Finset.univ u).card : ℚ) / (Fintype.card C : ℚ) := by
        simp [div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right
        (by exact_mod_cast (Finset.mem_filter.mp hu).2) (by positivity)
  calc
    _ ≤ colouringProbability {ξ : V → C | ∃ u ∈ I, ξ ∈ E u} :=
      colouringProbability_mono_event hsub
    _ ≤ ∑ u ∈ I, colouringProbability (E u) := colouringProbability_biUnion_le I E
    _ ≤ ∑ _u ∈ I, 2 / (Fintype.card C : ℚ) := Finset.sum_le_sum hbound
    _ = (I.card : ℚ) * (2 / (Fintype.card C : ℚ)) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      calc
        _ ≤ (Fintype.card V : ℚ) * (2 / (Fintype.card C : ℚ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr I.card_le_univ) (by positivity)
        _ = _ := by ring

end GraphReconstruction
