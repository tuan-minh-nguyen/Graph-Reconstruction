module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.BigOperators

/-!
# Uniform vertex colourings

We give each colouring `V → C` the same probability. This is the law obtained by drawing
the colour of each vertex independently and uniformly from the finite nonempty set `C`.
-/

@[expose] public section

open scoped BigOperators

namespace GraphReconstruction

variable {V C : Type*}

/-- The event probability for independent uniform colours on the finite vertex set `V`. -/
noncomputable def colouringProbability [Fintype V] [Fintype C] [Nonempty C]
    (event : Set (V → C)) : ℚ :=
  (Nat.card event : ℚ) / Nat.card (V → C)

/-- A colouring is monochromatic on `s` if all vertices in `s` have the same colour. -/
def monochromatic (ξ : V → C) (s : Finset V) : Prop :=
  ∀ ⦃v w⦄, v ∈ s → w ∈ s → ξ v = ξ w

/-- The vertices of colour `a` in the colouring `ξ`. -/
noncomputable def colourClass [Fintype V] (ξ : V → C) (a : C) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => ξ v = a)

@[simp] theorem mem_colourClass [Fintype V] {ξ : V → C} {a : C} {v : V} :
    v ∈ colourClass ξ a ↔ ξ v = a := by
  classical
  simp [colourClass]

private noncomputable def monochromaticEquiv (s : Finset V) {v : V} (hv : v ∈ s) :
    {ξ : V → C // monochromatic ξ s} ≃ C × ({w : V // w ∉ s} → C) := by
  classical
  refine
    { toFun := fun ξ => (ξ.val v, fun w => ξ.val w)
      invFun := fun f => ⟨fun w => if hw : w ∈ s then f.1 else f.2 ⟨w, hw⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro x y hx hy
    simp only [dif_pos hx, dif_pos hy]
  · intro ξ
    apply Subtype.ext
    funext w
    by_cases hw : w ∈ s
    · simpa only [dif_pos hw] using ξ.property hv hw
    · simp only [dif_neg hw]
  · intro f
    apply Prod.ext
    · simp only [dif_pos hv]
    · funext w
      simp only [dif_neg w.property]

variable [Fintype V] [Fintype C] [Nonempty C]

/-- The uniform probability mass function on colourings assigns the normalized count to
each event. -/
theorem uniformOfFintype_toOuterMeasure_eq_colouringProbability [DecidableEq V]
    (event : Set (V → C)) :
    (PMF.uniformOfFintype (V → C)).toOuterMeasure event =
      ENNReal.ofReal (colouringProbability event : ℝ) := by
  classical
  have hpos : (0 : ℝ) < Fintype.card (V → C) := Nat.cast_pos.mpr Fintype.card_pos
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, colouringProbability]
  simp only [Nat.card_eq_fintype_card, Rat.cast_div, Rat.cast_natCast,
    ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast]

/-- The uniform measure on colourings assigns the normalized count to each measurable event. -/
theorem uniformOfFintype_toMeasure_eq_colouringProbability [DecidableEq V]
    [MeasurableSpace (V → C)] {event : Set (V → C)} (hevent : MeasurableSet event) :
    (PMF.uniformOfFintype (V → C)).toMeasure event =
      ENNReal.ofReal (colouringProbability event : ℝ) := by
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hevent,
    uniformOfFintype_toOuterMeasure_eq_colouringProbability]

/-- The exact probability that a fixed nonempty set is monochromatic. -/
theorem colouringProbability_monochromatic (s : Finset V) (hs : s.Nonempty) :
    colouringProbability {ξ : V → C | monochromatic ξ s} =
      1 / (Fintype.card C : ℚ) ^ (s.card - 1) := by
  classical
  obtain ⟨v, hv⟩ := hs
  have hcount : Nat.card {ξ : V → C // monochromatic ξ s} =
      Fintype.card C * Fintype.card C ^ (Fintype.card V - s.card) := by
    rw [Nat.card_congr (monochromaticEquiv s hv), Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_fun]
    rw [Fintype.card_of_subtype sᶜ (fun w => Finset.mem_compl), Finset.card_compl]
  have hle : s.card ≤ Fintype.card V := s.card_le_univ
  have hpos : 0 < s.card := Finset.card_pos.mpr ⟨v, hv⟩
  have htotal : Fintype.card V = (Fintype.card V - s.card + 1) + (s.card - 1) := by
    omega
  have hpow : (Fintype.card C : ℚ) ^ Fintype.card V =
      ((Fintype.card C : ℚ) * (Fintype.card C : ℚ) ^ (Fintype.card V - s.card)) *
        (Fintype.card C : ℚ) ^ (s.card - 1) := by
    conv_lhs => rw [htotal, pow_add, pow_succ']
  have hC : (Fintype.card C : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold colouringProbability
  change (Nat.card {ξ : V → C // monochromatic ξ s} : ℚ) / _ = _
  rw [hcount, Nat.card_eq_fintype_card, Fintype.card_fun]
  simp only [Nat.cast_mul, Nat.cast_pow]
  rw [hpow, div_mul_eq_div_div, div_self (mul_ne_zero hC (pow_ne_zero _ hC))]

/-- A union bound for the uniform law on colourings. -/
theorem colouringProbability_biUnion_le {ι : Type*} (I : Finset ι) (E : ι → Set (V → C)) :
    colouringProbability {ξ | ∃ i ∈ I, ξ ∈ E i} ≤ ∑ i ∈ I, colouringProbability (E i) := by
  classical
  let events : ι → Finset (V → C) := fun i => Finset.univ.filter (fun ξ => ξ ∈ E i)
  have hleft : Nat.card (↥({ξ : V → C | ∃ i ∈ I, ξ ∈ E i})) = (I.biUnion events).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype _ (fun ξ => by simp [events, Finset.mem_biUnion])
  have hright (i : ι) : Nat.card (E i) = (events i).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype _ (fun ξ => by simp [events])
  simp_rw [colouringProbability, hleft, hright]
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr Finset.card_biUnion_le

omit [Fintype C] [Nonempty C] in
private theorem exists_monochromatic_four_iff {ξ : V → C} :
    (∃ s ∈ (Finset.univ : Finset V).powersetCard 4, monochromatic ξ s) ↔
      ∃ a, 4 ≤ (colourClass ξ a).card := by
  classical
  constructor
  · rintro ⟨s, hs, hmono⟩
    have hcard := (Finset.mem_powersetCard.mp hs).2
    obtain ⟨v, hv⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨ξ v, ?_⟩
    have hsub : s ⊆ colourClass ξ (ξ v) := fun _ hw => mem_colourClass.mpr (hmono hw hv)
    rw [← hcard]
    exact Finset.card_le_card hsub
  · rintro ⟨a, ha⟩
    obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq ha
    refine ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, ?_⟩
    intro v w hv hw
    exact (mem_colourClass.mp (hsub hv)).trans (mem_colourClass.mp (hsub hw)).symm

/-- The bound for failure of condition (i) in the colouring lemma. -/
theorem colouringProbability_exists_colourClass_card_ge_four_le :
    colouringProbability {ξ : V → C | ∃ a, 4 ≤ (colourClass ξ a).card} ≤
      ((Fintype.card V).choose 4 : ℚ) / (Fintype.card C : ℚ) ^ 3 := by
  classical
  let sets := (Finset.univ : Finset V).powersetCard 4
  calc
    _ = colouringProbability {ξ : V → C | ∃ s ∈ sets, monochromatic ξ s} := by
      congr 1
      ext ξ
      exact exists_monochromatic_four_iff.symm
    _ ≤ ∑ s ∈ sets, colouringProbability {ξ : V → C | monochromatic ξ s} :=
      colouringProbability_biUnion_le sets _
    _ = ∑ _s ∈ sets, 1 / (Fintype.card C : ℚ) ^ 3 := by
      apply Finset.sum_congr rfl
      intro s hs
      have hcard := (Finset.mem_powersetCard.mp hs).2
      have hnonempty : s.Nonempty := Finset.card_pos.mp (by omega)
      rw [colouringProbability_monochromatic s hnonempty, hcard]
    _ = _ := by
      simp [sets, div_eq_mul_inv]

/-- The joint probability for two four-element sets with a common vertex. -/
theorem colouringProbability_monochromatic_four_pair_of_inter_nonempty [DecidableEq V]
    (s t : Finset V) (hs : s.card = 4) (ht : t.card = 4) (hst : (s ∩ t).Nonempty) :
    colouringProbability {ξ : V → C | monochromatic ξ s ∧ monochromatic ξ t} =
      1 / (Fintype.card C : ℚ) ^ (7 - (s ∩ t).card) := by
  obtain ⟨v, hv⟩ := hst
  obtain ⟨hvs, hvt⟩ := Finset.mem_inter.mp hv
  have hevent : {ξ : V → C | monochromatic ξ s ∧ monochromatic ξ t} =
      {ξ : V → C | monochromatic ξ (s ∪ t)} := by
    ext ξ
    change (monochromatic ξ s ∧ monochromatic ξ t) ↔ monochromatic ξ (s ∪ t)
    constructor
    · rintro ⟨hξs, hξt⟩ x y hx hy
      have hsame (w : V) (hw : w ∈ s ∪ t) : ξ w = ξ v :=
        (Finset.mem_union.mp hw).elim (fun h => hξs h hvs) (fun h => hξt h hvt)
      exact (hsame x hx).trans (hsame y hy).symm
    · intro hξ
      constructor
      · intro x y hx hy
        exact hξ (Finset.mem_union_left _ hx) (Finset.mem_union_left _ hy)
      · intro x y hx hy
        exact hξ (Finset.mem_union_right _ hx) (Finset.mem_union_right _ hy)
  have hunion : (s ∪ t).Nonempty := ⟨v, Finset.mem_union_left _ hvs⟩
  have hcard := Finset.card_union_add_card_inter s t
  have hexp : (s ∪ t).card - 1 = 7 - (s ∩ t).card := by omega
  rw [hevent, colouringProbability_monochromatic _ hunion, hexp]

end GraphReconstruction
