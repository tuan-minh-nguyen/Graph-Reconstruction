module

public import GraphReconstruction.ColouringWitnesses
public import Mathlib.Data.Sigma.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Finite expectations and the size-biased colouring comparison

These are the finite expectation calculations in Sections 3.2 and 3.3 of
the manuscript. The sample space is finite, and the measure is uniform.
We do not assume an equality of biased observation laws in proving the
moment formulas; that equality must be proved separately by switching.
-/

@[expose] public section

open scoped BigOperators Classical

namespace GraphReconstruction

section FiniteExpectations

variable {Ω I : Type*} [Fintype Ω]

/-- Expectation with respect to the uniform law on a finite sample space. -/
noncomputable def finiteMean (f : Ω → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card Ω : ℝ)

theorem finiteMean_mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    finiteMean f ≤ finiteMean g := by
  unfold finiteMean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

theorem finiteMean_nonneg {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ finiteMean f := by
  unfold finiteMean
  exact div_nonneg (Finset.sum_nonneg fun x _ => h x) (by positivity)

theorem finiteMean_const [Nonempty Ω] (c : ℝ) :
    finiteMean (fun _ : Ω => c) = c := by
  unfold finiteMean
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  field_simp

theorem finiteMean_add (f g : Ω → ℝ) :
    finiteMean (fun x => f x + g x) = finiteMean f + finiteMean g := by
  simp only [finiteMean, Finset.sum_add_distrib, add_div]

theorem finiteMean_sub (f g : Ω → ℝ) :
    finiteMean (fun x => f x - g x) = finiteMean f - finiteMean g := by
  simp only [finiteMean, Finset.sum_sub_distrib, sub_div]

theorem finiteMean_mul_const (f : Ω → ℝ) (c : ℝ) :
    finiteMean (fun x => f x * c) = finiteMean f * c := by
  simp only [finiteMean, ← Finset.sum_mul]
  ring

theorem finiteMean_const_mul (c : ℝ) (f : Ω → ℝ) :
    finiteMean (fun x => c * f x) = c * finiteMean f := by
  simpa only [mul_comm] using finiteMean_mul_const f c

theorem finiteMean_div_const (f : Ω → ℝ) (c : ℝ) :
    finiteMean (fun x => f x / c) = finiteMean f / c := by
  simp only [div_eq_mul_inv, finiteMean_mul_const]

theorem finiteMean_sum_finset (s : Finset I) (f : I → Ω → ℝ) :
    finiteMean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, finiteMean (f i) := by
  unfold finiteMean
  rw [← Finset.sum_div, Finset.sum_comm]

theorem finiteMean_sum [Fintype I] (f : I → Ω → ℝ) :
    finiteMean (fun x => ∑ i, f i x) = ∑ i, finiteMean (f i) :=
  finiteMean_sum_finset Finset.univ f

/-- The indicator of an event in a finite sample space. -/
noncomputable def finiteEventIndicator (E : Set Ω) (x : Ω) : ℝ :=
  @ite ℝ (x ∈ E) (Classical.propDecidable _) 1 0

theorem finiteEventIndicator_mul (E F : Set Ω) (x : Ω) :
    finiteEventIndicator E x * finiteEventIndicator F x =
      finiteEventIndicator (E ∩ F) x := by
  classical
  by_cases he : x ∈ E <;> by_cases hf : x ∈ F <;>
    simp [finiteEventIndicator, he, hf]

theorem finiteMean_indicator (E : Set Ω) :
    finiteMean (finiteEventIndicator E) =
      (Nat.card E : ℝ) / (Fintype.card Ω : ℝ) := by
  classical
  have hc : Nat.card E = (Finset.univ.filter (fun x => x ∈ E)).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype _ (fun x => by simp)
  unfold finiteMean finiteEventIndicator
  rw [hc]
  congr 1
  rw [← Finset.sum_filter]
  simp

/-- Agreement of the finite-expectation convention with the existing exact
rational colouring probability. -/
theorem finiteMean_indicator_colouringProbability
    {V C : Type*} [Fintype V] [Fintype C] [Nonempty C] (E : Set (V → C)) :
    finiteMean (finiteEventIndicator E) = (colouringProbability E : ℝ) := by
  classical
  rw [finiteMean_indicator, colouringProbability]
  simp only [Rat.cast_div, Rat.cast_natCast, Nat.card_eq_fintype_card]

/-- The same comparison with the canonical function-type enumeration induced
by decidable equality on the vertices. -/
theorem finiteMean_indicator_colouringProbability_of_decidable
    {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [Nonempty C]
    (E : Set (V → C)) :
    finiteMean (finiteEventIndicator E) = (colouringProbability E : ℝ) := by
  rw [finiteMean_indicator, colouringProbability]
  simp only [Rat.cast_div, Rat.cast_natCast, Nat.card_eq_fintype_card]

/-- The number of occurrences of the events E i. -/
noncomputable def finiteEventCount [Fintype I] (E : I → Set Ω) (x : Ω) : ℝ :=
  ∑ i, finiteEventIndicator (E i) x

theorem finiteMean_eventCount [Fintype I] (E : I → Set Ω) :
    finiteMean (finiteEventCount E) =
      ∑ i, finiteMean (finiteEventIndicator (E i)) := by
  exact finiteMean_sum (fun i => finiteEventIndicator (E i))

theorem finiteMean_eventCount_sq [Fintype I] (E : I → Set Ω) :
    finiteMean (fun x => finiteEventCount E x ^ 2) =
      ∑ i, ∑ j, finiteMean (finiteEventIndicator (E i ∩ E j)) := by
  classical
  calc
    _ = finiteMean (fun x => ∑ i, ∑ j, finiteEventIndicator (E i ∩ E j) x) := by
      congr 1
      funext x
      simp only [finiteEventCount, pow_two, Finset.sum_mul_sum, finiteEventIndicator_mul]
    _ = _ := by simp_rw [finiteMean_sum]

/-- The count normalized by its expectation is the density used in Section 3.2. -/
noncomputable def countDensity [Fintype I] (E : I → Set Ω) (p : ℝ) (x : Ω) : ℝ :=
  finiteEventCount E x / ((Fintype.card I : ℝ) * p)

theorem finiteMean_countDensity [Fintype I] [Nonempty I]
    (E : I → Set Ω) {p : ℝ} (hp : 0 < p)
    (hE : ∀ i, finiteMean (finiteEventIndicator (E i)) = p) :
    finiteMean (countDensity E p) = 1 := by
  unfold countDensity
  rw [finiteMean_div_const, finiteMean_eventCount]
  simp only [hE, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact div_self (ne_of_gt (mul_pos (by positivity) hp))

theorem finiteMean_countDensity_sq [Fintype I] (E : I → Set Ω) (p : ℝ) :
    finiteMean (fun x => countDensity E p x ^ 2) =
      (∑ i, ∑ j, finiteMean (finiteEventIndicator (E i ∩ E j))) /
        ((Fintype.card I : ℝ) * p) ^ 2 := by
  simp only [countDensity, div_pow, finiteMean_div_const, finiteMean_eventCount_sq]

/-- The size-biased expectation is the average of the conditional expectations
given the individual events, when all the events have the same probability p.
The identity is valid for every test function, including a conditional error
probability for a random walk with its colouring fixed. -/
theorem finiteMean_countDensity_mul [Fintype I] (E : I → Set Ω)
    (p : ℝ) (f : Ω → ℝ) :
    finiteMean (fun x => countDensity E p x * f x) =
      finiteMean (fun i : I =>
        finiteMean (fun x => finiteEventIndicator (E i) x * f x) / p) := by
  calc
    _ = finiteMean (fun x =>
        (∑ i, finiteEventIndicator (E i) x * f x) / ((Fintype.card I : ℝ) * p)) := by
      congr 1
      funext x
      simp only [countDensity, finiteEventCount, div_mul_eq_mul_div, Finset.sum_mul]
    _ = _ := by
      rw [finiteMean_div_const, finiteMean_sum, finiteMean_div_const]
      change (∑ i, finiteMean (fun x => finiteEventIndicator (E i) x * f x)) /
          ((Fintype.card I : ℝ) * p) =
        ((∑ i, finiteMean (fun x => finiteEventIndicator (E i) x * f x)) /
          (Fintype.card I : ℝ)) / p
      ring

/-- The centered second moment is the variance of a density of mean one. -/
theorem finiteMean_density_centered_sq [Nonempty Ω] (w : Ω → ℝ)
    (hw : finiteMean w = 1) :
    finiteMean (fun x => (w x - 1) ^ 2) = finiteMean (fun x => w x ^ 2) - 1 := by
  calc
    _ = finiteMean (fun x => w x ^ 2 - 2 * w x + 1) := by
      congr 1
      funext x
      ring
    _ = _ := by
      rw [finiteMean_add, finiteMean_sub, finiteMean_const_mul, finiteMean_const, hw]
      ring

/-- Cauchy--Schwarz in the form used for a conditional probability f in [0,1].
The function w need not be nonnegative. -/
theorem finiteMean_density_error_sq_le (w f : Ω → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    finiteMean (fun x => w x * f x) ^ 2 ≤
      finiteMean (fun x => w x ^ 2) * finiteMean f := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (Finset.univ : Finset Ω) (r := fun x => w x * f x)
    (f := fun x => w x ^ 2) (g := f)
    (fun _ _ => sq_nonneg _) (fun x _ => hf0 x)
    (fun x _ => by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left
        (by nlinarith [mul_nonneg (hf0 x) (sub_nonneg.mpr (hf1 x))]) (sq_nonneg _))
  unfold finiteMean
  rw [div_pow, div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

/-- The absolute change in the probability of any event under a density w is
bounded by the square root of its centered second moment. The same bound
applies after adjoining the walk and independent randomization, by taking f
to be the conditional probability of that event given the colouring. -/
theorem finiteMean_density_error_abs_le [Nonempty Ω] (w f : Ω → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    |finiteMean (fun x => w x * f x) - finiteMean f| ≤
      Real.sqrt (finiteMean (fun x => (w x - 1) ^ 2)) := by
  have h := finiteMean_density_error_sq_le (fun x => w x - 1) f hf0 hf1
  have hrewrite : finiteMean (fun x => (w x - 1) * f x) =
      finiteMean (fun x => w x * f x) - finiteMean f := by
    simp only [sub_mul, one_mul, finiteMean_sub]
  rw [hrewrite] at h
  have hnonneg : 0 ≤ finiteMean (fun x => (w x - 1) ^ 2) :=
    finiteMean_nonneg (fun _ => sq_nonneg _)
  have hfle : finiteMean f ≤ 1 := by
    rw [← finiteMean_const (Ω := Ω) 1]
    exact finiteMean_mono hf1
  have hs : (finiteMean (fun x => w x * f x) - finiteMean f) ^ 2 ≤
      finiteMean (fun x => (w x - 1) ^ 2) :=
    h.trans (by simpa using mul_le_mul_of_nonneg_left hfle hnonneg)
  have hroot := Real.sqrt_le_sqrt hs
  rwa [Real.sqrt_sq_eq_abs] at hroot

end FiniteExpectations

section FourTypeOverlaps

/-- A selection of one vertex of each of the four types. The size of type i
is k i, and the four types are disjoint. -/
abbrev FourSelection (k : Fin 4 → ℕ) := (i : Fin 4) → Fin (k i)

/-- The types on which two selections choose the same vertex. -/
def matchingTypes {k : Fin 4 → ℕ} (x y : FourSelection k) : Finset (Fin 4) :=
  Finset.univ.filter (fun i => x i = y i)

/-- Exact number of selections matching a specified selection on a prescribed
set of types. This proves the product probability estimate without assuming
independence of the overlap indicators. -/
theorem card_selections_matching {k : Fin 4 → ℕ} (x : FourSelection k)
    (s : Finset (Fin 4)) :
    (Finset.univ.filter (fun y : FourSelection k => ∀ i ∈ s, y i = x i)).card =
      ∏ i : Fin 4, if i ∈ s then 1 else k i := by
  classical
  let A : (i : Fin 4) → Finset (Fin (k i)) := fun i =>
    if i ∈ s then {x i} else Finset.univ
  have he : (Finset.univ.filter (fun y : FourSelection k => ∀ i ∈ s, y i = x i)) =
      Fintype.piFinset A := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i ∈ s
      · simp [A, hi, h i hi]
      · simp [A, hi]
    · intro h i hi
      simpa [A, hi] using h i
  rw [he, Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [A, hi]

/-- Given a fixed selection, the probability that a uniform second selection
matches it on each of the prescribed types is a product of inverse type sizes. -/
theorem finiteMean_match_subset {k : Fin 4 → ℕ} (x : FourSelection k)
    (s : Finset (Fin 4)) (hk : ∀ i, 0 < k i) :
    finiteMean (finiteEventIndicator
      {y : FourSelection k | ∀ i ∈ s, y i = x i}) =
        ∏ i ∈ s, (k i : ℝ)⁻¹ := by
  classical
  let E : Set (FourSelection k) := {y | ∀ i ∈ s, y i = x i}
  have hc : Nat.card E =
      (Finset.univ.filter (fun y : FourSelection k => ∀ i ∈ s, y i = x i)).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype _ (fun y => by simp [E])
  rw [finiteMean_indicator, hc, card_selections_matching, Fintype.card_pi]
  simp only [Fintype.card_fin, Nat.cast_prod]
  rw [← Finset.prod_div_distrib]
  have he : (∏ i : Fin 4, ((if i ∈ s then 1 else k i : ℕ) : ℝ) / (k i : ℝ)) =
      ∏ i : Fin 4, if i ∈ s then (k i : ℝ)⁻¹ else 1 := by
    apply Finset.prod_congr rfl
    intro i _
    have hi : (k i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hk i))
    by_cases hs : i ∈ s <;> simp [hs, hi, one_div]
  rw [he, ← Finset.prod_filter]
  simp

/-- The overlap bound for a prescribed set of types, when every type has at
least K vertices. -/
theorem finiteMean_match_subset_le {k : Fin 4 → ℕ} (x : FourSelection k)
    (s : Finset (Fin 4)) {K : ℝ} (hK : 0 < K)
    (hk : ∀ i, K ≤ (k i : ℝ)) :
    finiteMean (finiteEventIndicator
      {y : FourSelection k | ∀ i ∈ s, y i = x i}) ≤ K⁻¹ ^ s.card := by
  have hk' (i : Fin 4) : 0 < k i := by
    exact_mod_cast hK.trans_le (hk i)
  rw [finiteMean_match_subset x s hk', ← Finset.prod_const]
  apply Finset.prod_le_prod
  · intro i _
    positivity
  · intro i _
    exact inv_anti₀ hK (hk i)

end FourTypeOverlaps

/-- The numerical step of the two-graph lower bound: if the two biased error
probabilities sum to at least one and each satisfies Cauchy--Schwarz with
second moment at most B, then one of the original errors is at least 1/(4B). -/
theorem max_error_ge_of_biased_errors {B p q a b : ℝ}
    (hB : 0 < B) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 1 ≤ a + b) (hp : a ^ 2 ≤ B * p) (hq : b ^ 2 ≤ B * q) :
    1 / (4 * B) ≤ max p q := by
  have hmaxp := le_max_left p q
  have hmaxq := le_max_right p q
  have hp' := hp.trans (mul_le_mul_of_nonneg_left hmaxp hB.le)
  have hq' := hq.trans (mul_le_mul_of_nonneg_left hmaxq hB.le)
  have hsum : 1 ≤ (a + b) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ a + b + 1 by linarith)]
  apply (div_le_iff₀ (by positivity : 0 < 4 * B)).2
  nlinarith [sq_nonneg (a - b)]


section RelativeVariance

/-- Exact relative variance of the event count written as an average over
two independent uniformly chosen events. -/
theorem finiteMean_countDensity_centered_sq_eq_pair
    {Ω I : Type*} [Fintype Ω] [Nonempty Ω] [Fintype I] [Nonempty I]
    (E : I → Set Ω) {p : ℝ} (hp : 0 < p)
    (hE : ∀ i, finiteMean (finiteEventIndicator (E i)) = p) :
    finiteMean (fun x => (countDensity E p x - 1) ^ 2) =
      finiteMean (fun i : I => finiteMean (fun j : I =>
        finiteMean (finiteEventIndicator (E i ∩ E j)) / p ^ 2 - 1)) := by
  rw [finiteMean_density_centered_sq _ (finiteMean_countDensity E hp hE),
    finiteMean_countDensity_sq]
  let J : I → I → ℝ := fun i j => finiteMean (finiteEventIndicator (E i ∩ E j))
  change (∑ i, ∑ j, J i j) / ((Fintype.card I : ℝ) * p) ^ 2 - 1 =
    finiteMean (fun i : I => finiteMean (fun j : I => J i j / p ^ 2 - 1))
  simp only [finiteMean_sub, finiteMean_const]
  congr 1
  unfold finiteMean
  simp_rw [← Finset.sum_div, div_div]
  ring

/-- A selection regarded as a four-element vertex set, using an embedding
of the disjoint union of its four types into the vertex set. -/
def fourSelectionSet {V : Type*} [DecidableEq V] {k : Fin 4 → ℕ}
    (e : (Σ i : Fin 4, Fin (k i)) ↪ V) (x : FourSelection k) : Finset V :=
  Finset.univ.image (fun i => e ⟨i, x i⟩)

private theorem fourSelection_injective {V : Type*} {k : Fin 4 → ℕ}
    (e : (Σ i : Fin 4, Fin (k i)) ↪ V) (x : FourSelection k) :
    Function.Injective (fun i : Fin 4 => e ⟨i, x i⟩) := by
  intro i j h
  exact congrArg Sigma.fst (e.injective h)

theorem fourSelectionSet_card {V : Type*} [DecidableEq V] {k : Fin 4 → ℕ}
    (e : (Σ i : Fin 4, Fin (k i)) ↪ V) (x : FourSelection k) :
    (fourSelectionSet e x).card = 4 := by
  rw [fourSelectionSet, Finset.card_image_of_injective _ (fourSelection_injective e x)]
  simp

/-- The number of common vertices of two selected sets is exactly the
number of types on which their selections agree. -/
theorem fourSelectionSet_inter_card {V : Type*} [DecidableEq V] {k : Fin 4 → ℕ}
    (e : (Σ i : Fin 4, Fin (k i)) ↪ V) (x y : FourSelection k) :
    (fourSelectionSet e x ∩ fourSelectionSet e y).card = (matchingTypes x y).card := by
  have he : fourSelectionSet e x ∩ fourSelectionSet e y =
      (matchingTypes x y).image (fun i => e ⟨i, x i⟩) := by
    ext v
    simp only [fourSelectionSet, matchingTypes, Finset.mem_inter, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      have hσ : (⟨i, x i⟩ : Σ i : Fin 4, Fin (k i)) = ⟨j, y j⟩ :=
        e.injective (hi.trans hj.symm)
      have hij : i = j := congrArg Sigma.fst hσ
      subst j
      exact ⟨i, eq_of_heq (Sigma.mk.inj_iff.mp hσ).2, hi⟩
    · rintro ⟨i, hxy, hi⟩
      exact ⟨⟨i, hi⟩, ⟨i, by simpa only [← hxy] using hi⟩⟩
  rw [he, Finset.card_image_of_injective _ (fourSelection_injective e x)]

/-- The event that a selected set of four vertices is monochromatic. -/
def selectionEvent {V C : Type*} [DecidableEq V] {k : Fin 4 → ℕ}
    (e : (Σ i : Fin 4, Fin (k i)) ↪ V) (x : FourSelection k) : Set (V → C) :=
  {ξ | monochromatic ξ (fourSelectionSet e x)}

theorem selectionEvent_mean {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [Nonempty C] {k : Fin 4 → ℕ}
    (e : (Σ i : Fin 4, Fin (k i)) ↪ V) (x : FourSelection k) :
    finiteMean (finiteEventIndicator (selectionEvent (C := C) e x)) =
      1 / (Fintype.card C : ℝ) ^ 3 := by
  have hc := fourSelectionSet_card e x
  have hn : (fourSelectionSet e x).Nonempty := Finset.card_pos.mp (by omega)
  rw [finiteMean_indicator_colouringProbability_of_decidable, selectionEvent,
    colouringProbability_monochromatic _ hn, hc]
  push_cast
  norm_num

/-- The excess relative joint probability of two selections. -/
noncomputable def overlapExcess {k : Fin 4 → ℕ} (m : ℝ) (x y : FourSelection k) : ℝ :=
  if 2 ≤ (matchingTypes x y).card then m ^ ((matchingTypes x y).card - 1) - 1 else 0

/-- The relative joint probability for two four-vertex monochromatic events.
Overlaps of size zero or one contribute zero to the centered second moment. -/
theorem selectionEvent_relative_joint {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [Nonempty C] {k : Fin 4 → ℕ}
    (e : (Σ i : Fin 4, Fin (k i)) ↪ V) (x y : FourSelection k) :
    finiteMean (finiteEventIndicator (selectionEvent (C := C) e x ∩ selectionEvent e y)) /
        (1 / (Fintype.card C : ℝ) ^ 3) ^ 2 - 1 =
      overlapExcess (Fintype.card C : ℝ) x y := by
  classical
  let s := fourSelectionSet e x
  let t := fourSelectionSet e y
  let r := (matchingTypes x y).card
  let M : ℝ := Fintype.card C
  have hM : 0 < M := by dsimp [M]; positivity
  have hs : s.card = 4 := fourSelectionSet_card e x
  have ht : t.card = 4 := fourSelectionSet_card e y
  have hr : (s ∩ t).card = r := fourSelectionSet_inter_card e x y
  have hrle : r ≤ 4 := by
    dsimp [r]
    simpa using (matchingTypes x y).card_le_univ
  have hset : selectionEvent (C := C) e x ∩ selectionEvent e y =
      {ξ : V → C | monochromatic ξ s ∧ monochromatic ξ t} := rfl
  rw [finiteMean_indicator_colouringProbability_of_decidable, hset]
  change (colouringProbability {ξ : V → C | monochromatic ξ s ∧ monochromatic ξ t} : ℝ) /
    (1 / M ^ 3) ^ 2 - 1 = if 2 ≤ r then M ^ (r - 1) - 1 else 0
  by_cases h0 : r = 0
  · have hd : Disjoint s t := Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp (hr.trans h0))
    rw [colouringProbability_monochromatic_disjoint s t
      (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) hd, hs, ht]
    push_cast
    norm_num [h0] <;> field_simp [ne_of_gt hM] <;> ring
  · have hn : (s ∩ t).Nonempty := Finset.card_pos.mp (by omega)
    rw [colouringProbability_monochromatic_four_pair_of_inter_nonempty s t hs ht hn, hr]
    push_cast
    change (1 / M ^ (7 - r)) / (1 / M ^ 3) ^ 2 - 1 =
      if 2 ≤ r then M ^ (r - 1) - 1 else 0
    have he : M ^ (7 - r) * M ^ (r - 1) = M ^ 6 := by
      rw [← pow_add]
      congr 1
      omega
    have hquot : (1 / M ^ (7 - r)) / (1 / M ^ 3) ^ 2 = M ^ (r - 1) := by
      calc
        _ = M ^ 6 / M ^ (7 - r) := by
          field_simp [ne_of_gt hM]
          <;> ring
        _ = _ := (div_eq_iff (pow_ne_zero _ (ne_of_gt hM))).mpr (by
          rw [mul_comm, he])
    rw [hquot]
    by_cases h2 : 2 ≤ r
    · rw [if_pos h2]
    · have h1 : r = 1 := by omega
      simp [h1]

/-- The pointwise overlap contribution is bounded by a sum over prescribed
subsets of two, three or four matching types. -/
noncomputable def subsetOverlapCost {k : Fin 4 → ℕ} (m : ℝ)
    (x y : FourSelection k) (r : ℕ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard r,
    m ^ (r - 1) * finiteEventIndicator {z : FourSelection k | ∀ i ∈ s, z i = x i} y

theorem overlapExcess_le_subsetCosts {k : Fin 4 → ℕ} {m : ℝ} (hm : 0 ≤ m)
    (x y : FourSelection k) :
    overlapExcess m x y ≤ subsetOverlapCost m x y 2 +
      subsetOverlapCost m x y 3 + subsetOverlapCost m x y 4 := by
  classical
  have hcost (r : ℕ) : 0 ≤ subsetOverlapCost m x y r := by
    unfold subsetOverlapCost
    apply Finset.sum_nonneg
    intro s _
    apply mul_nonneg (pow_nonneg hm _)
    unfold finiteEventIndicator
    split <;> norm_num
  let S := matchingTypes x y
  have hcard : S.card ≤ 4 := by simpa using S.card_le_univ
  have hterm (r : ℕ) (hr : S.card = r) :
      m ^ (r - 1) ≤ subsetOverlapCost m x y r := by
    have hS : S ∈ (Finset.univ : Finset (Fin 4)).powersetCard r :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hr⟩
    have hind : finiteEventIndicator {z : FourSelection k | ∀ i ∈ S, z i = x i} y = 1 := by
      have h : ∀ i ∈ S, y i = x i := by
        intro i hi
        exact ((Finset.mem_filter.mp hi).2).symm
      unfold finiteEventIndicator
      split
      · rfl
      · rename_i hn
        exact (hn h).elim
    have h := Finset.single_le_sum
      (s := (Finset.univ : Finset (Fin 4)).powersetCard r)
      (f := fun s => m ^ (r - 1) *
        finiteEventIndicator {z : FourSelection k | ∀ i ∈ s, z i = x i} y)
      (fun s _ => by
        apply mul_nonneg (pow_nonneg hm _)
        unfold finiteEventIndicator
        split <;> norm_num) hS
    rw [hind, mul_one] at h
    exact h
  change (if 2 ≤ S.card then m ^ (S.card - 1) - 1 else 0) ≤ _
  split_ifs with h
  · have hr : S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
    rcases hr with hr | hr | hr
    · rw [hr]
      linarith [hterm 2 hr, hcost 3, hcost 4]
    · rw [hr]
      linarith [hterm 3 hr, hcost 2, hcost 4]
    · rw [hr]
      linarith [hterm 4 hr, hcost 2, hcost 3]
  · linarith [hcost 2, hcost 3, hcost 4]

theorem finiteMean_subsetOverlapCost_le {k : Fin 4 → ℕ} {K m : ℝ}
    (hK : 0 < K) (hk : ∀ i, K ≤ (k i : ℝ)) (hm : 0 ≤ m)
    (x : FourSelection k) (r : ℕ) :
    finiteMean (fun y => subsetOverlapCost m x y r) ≤
      (Nat.choose 4 r : ℝ) * (m ^ (r - 1) * K⁻¹ ^ r) := by
  classical
  let F := (Finset.univ : Finset (Fin 4)).powersetCard r
  change finiteMean (fun y => ∑ s ∈ F, m ^ (r - 1) *
    finiteEventIndicator {z : FourSelection k | ∀ i ∈ s, z i = x i} y) ≤ _
  rw [finiteMean_sum_finset]
  simp only [finiteMean_const_mul]
  calc
    _ ≤ ∑ _s ∈ F, m ^ (r - 1) * K⁻¹ ^ r := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hm _)
      have h := finiteMean_match_subset_le x s hK hk
      rwa [(Finset.mem_powersetCard.mp hs).2] at h
    _ = _ := by
      simp [F, nsmul_eq_mul]

/-- Uniform bound on the mean relative covariance of a fixed selection with
an independent uniform second selection. -/
theorem finiteMean_overlapExcess_le {k : Fin 4 → ℕ} {K m : ℝ}
    (hK : 0 < K) (hk : ∀ i, K ≤ (k i : ℝ)) (hm : 0 ≤ m)
    (x : FourSelection k) :
    finiteMean (fun y => overlapExcess m x y) ≤
      6 * m / K ^ 2 + 4 * m ^ 2 / K ^ 3 + m ^ 3 / K ^ 4 := by
  calc
    _ ≤ finiteMean (fun y => subsetOverlapCost m x y 2 +
        subsetOverlapCost m x y 3 + subsetOverlapCost m x y 4) :=
      finiteMean_mono (overlapExcess_le_subsetCosts hm x)
    _ ≤ (Nat.choose 4 2 : ℝ) * (m ^ (2 - 1) * K⁻¹ ^ 2) +
        (Nat.choose 4 3 : ℝ) * (m ^ (3 - 1) * K⁻¹ ^ 3) +
        (Nat.choose 4 4 : ℝ) * (m ^ (4 - 1) * K⁻¹ ^ 4) := by
      rw [finiteMean_add, finiteMean_add]
      exact add_le_add (add_le_add
        (finiteMean_subsetOverlapCost_le hK hk hm x 2)
        (finiteMean_subsetOverlapCost_le hK hk hm x 3))
        (finiteMean_subsetOverlapCost_le hK hk hm x 4)
    _ = _ := by
      norm_num [Nat.choose, inv_pow, div_eq_mul_inv]
      <;> ring

/-- The graph-specific relative variance bound in Section 3.2.
The index type consists of one selected vertex from each of four disjoint
types, and each type has size at least K. The count is exactly the sum of
the indicators of the monochromatic selection events. -/
theorem fourSelection_countDensity_variance_le
    {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [Nonempty C]
    {k : Fin 4 → ℕ} (e : (Σ i : Fin 4, Fin (k i)) ↪ V)
    {K : ℝ} (hK : 0 < K) (hk : ∀ i, K ≤ (k i : ℝ)) :
    finiteMean (fun ξ : V → C =>
      (countDensity (selectionEvent e) (1 / (Fintype.card C : ℝ) ^ 3) ξ - 1) ^ 2) ≤
      6 * (Fintype.card C : ℝ) / K ^ 2 +
      4 * (Fintype.card C : ℝ) ^ 2 / K ^ 3 + (Fintype.card C : ℝ) ^ 3 / K ^ 4 := by
  classical
  letI : Nonempty (FourSelection k) := ⟨fun i =>
    ⟨0, by exact_mod_cast hK.trans_le (hk i)⟩⟩
  let p : ℝ := 1 / (Fintype.card C : ℝ) ^ 3
  have hp : 0 < p := by dsimp [p]; positivity
  have hE (x : FourSelection k) :
      finiteMean (finiteEventIndicator (selectionEvent (C := C) e x)) = p :=
    selectionEvent_mean e x
  rw [finiteMean_countDensity_centered_sq_eq_pair (selectionEvent e) hp hE]
  simp_rw [p, selectionEvent_relative_joint]
  calc
    _ ≤ finiteMean (fun _ : FourSelection k =>
        6 * (Fintype.card C : ℝ) / K ^ 2 +
        4 * (Fintype.card C : ℝ) ^ 2 / K ^ 3 + (Fintype.card C : ℝ) ^ 3 / K ^ 4) :=
      finiteMean_mono (fun x => finiteMean_overlapExcess_le hK hk (by positivity) x)
    _ = _ := finiteMean_const _

end RelativeVariance


/-- Nonnegativity of the monochromatic-count density. -/
theorem countDensity_nonneg {Ω I : Type*} [Fintype I]
    (E : I → Set Ω) {p : ℝ} (hp : 0 ≤ p) (x : Ω) :
    0 ≤ countDensity E p x := by
  classical
  unfold countDensity finiteEventCount
  apply div_nonneg _ (mul_nonneg (by positivity) hp)
  apply Finset.sum_nonneg
  intro i _
  unfold finiteEventIndicator
  split <;> norm_num

/-- A uniform finite expectation is invariant under a permutation of its
sample space. -/
theorem finiteMean_comp_perm {Ω : Type*} [Fintype Ω]
    (e : Equiv.Perm Ω) (f : Ω → ℝ) :
    finiteMean (fun x => f (e x)) = finiteMean f := by
  unfold finiteMean
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

end GraphReconstruction
