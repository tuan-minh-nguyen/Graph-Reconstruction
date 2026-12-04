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
  ring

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
  ring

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
      have hx1 : x ≠ q.1 := fun h => hx (h ▸ h1)
      have hx2 : x ≠ q.2 := fun h => hx (h ▸ h2)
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

end GraphReconstruction
