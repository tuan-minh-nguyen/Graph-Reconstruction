module

public import GraphReconstruction.Colouring
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

/-!
# Colouring estimates for Lemma 2.1

We compute the joint probability for disjoint monochromatic sets and bound the
probability that a fixed monochromatic triple has an outside witness whose colour
is not singleton.
-/

@[expose] public section

open scoped BigOperators

namespace GraphReconstruction

variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty C]

theorem colouringProbability_mono_event {A B : Set (V → C)} (h : A ⊆ B) :
    colouringProbability A ≤ colouringProbability B := by
  have hc : Nat.card A ≤ Nat.card B :=
    Nat.card_le_card_of_injective (fun x : A => (⟨x.val, h x.property⟩ : B))
      (fun x y hxy => Subtype.ext (congrArg (fun z : B => z.val) hxy))
  unfold colouringProbability
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg _)

private noncomputable def disjointMonochromaticEquiv [DecidableEq V]
    (s t : Finset V) (hd : Disjoint s t) {v w : V} (hv : v ∈ s) (hw : w ∈ t) :
    {ξ : V → C // monochromatic ξ s ∧ monochromatic ξ t} ≃
      C × (C × ({x : V // x ∉ s ∪ t} → C)) := by
  classical
  have ht (x : V) (hx : x ∈ t) : x ∉ s :=
    fun h => Finset.disjoint_left.mp hd h hx
  refine
    { toFun := fun ξ => (ξ.val v, ξ.val w, fun x => ξ.val x)
      invFun := fun f => ⟨fun x => if hx : x ∈ s then f.1
        else if hy : x ∈ t then f.2.1 else f.2.2 ⟨x, by simp [hx, hy]⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · constructor
    · intro x y hx hy
      simp only [dif_pos hx, dif_pos hy]
    · intro x y hx hy
      simp only [dif_neg (ht x hx), dif_neg (ht y hy), dif_pos hx, dif_pos hy]
  · intro ξ
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ s
    · simpa only [dif_pos hx] using ξ.property.1 hv hx
    · by_cases hy : x ∈ t
      · simpa only [dif_neg hx, dif_pos hy] using ξ.property.2 hw hy
      · simp only [dif_neg hx, dif_neg hy]
  · intro f
    apply Prod.ext
    · simp only [dif_pos hv]
    · apply Prod.ext
      · simp only [dif_neg (ht w hw), dif_pos hw]
      · funext x
        have hx : x.val ∉ s := fun h => x.property (Finset.mem_union_left _ h)
        have hy : x.val ∉ t := fun h => x.property (Finset.mem_union_right _ h)
        simp only [dif_neg hx, dif_neg hy]

/-- For disjoint nonempty sets the two monochromatic events are independent. -/
theorem colouringProbability_monochromatic_disjoint [DecidableEq V]
    (s t : Finset V) (hs : s.Nonempty) (ht : t.Nonempty) (hd : Disjoint s t) :
    colouringProbability {ξ : V → C | monochromatic ξ s ∧ monochromatic ξ t} =
      1 / (Fintype.card C : ℚ) ^ (s.card - 1 + (t.card - 1)) := by
  classical
  obtain ⟨v, hv⟩ := hs
  obtain ⟨w, hw⟩ := ht
  have hcount : Nat.card {ξ : V → C // monochromatic ξ s ∧ monochromatic ξ t} =
      Fintype.card C * (Fintype.card C * Fintype.card C ^
        (Fintype.card V - (s ∪ t).card)) := by
    rw [Nat.card_congr (disjointMonochromaticEquiv s t hd hv hw),
      Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun]
    rw [Fintype.card_of_subtype (s ∪ t)ᶜ (fun x => Finset.mem_compl),
      Finset.card_compl]
  have hle : (s ∪ t).card ≤ Fintype.card V := (s ∪ t).card_le_univ
  have hsc : 0 < s.card := Finset.card_pos.mpr ⟨v, hv⟩
  have htc : 0 < t.card := Finset.card_pos.mpr ⟨w, hw⟩
  have hu := Finset.card_union_of_disjoint hd
  have htotal : Fintype.card V =
      (Fintype.card V - (s ∪ t).card + 1 + 1) + (s.card - 1 + (t.card - 1)) := by
    omega
  have hpow : (Fintype.card C : ℚ) ^ Fintype.card V =
      ((Fintype.card C : ℚ) * ((Fintype.card C : ℚ) *
        (Fintype.card C : ℚ) ^ (Fintype.card V - (s ∪ t).card))) *
        (Fintype.card C : ℚ) ^ (s.card - 1 + (t.card - 1)) := by
    conv_lhs => rw [htotal, pow_add, pow_succ', pow_succ']
  have hC : (Fintype.card C : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold colouringProbability
  change (Nat.card {ξ : V → C // monochromatic ξ s ∧ monochromatic ξ t} : ℚ) / _ = _
  rw [hcount, Nat.card_eq_fintype_card, Fintype.card_fun]
  simp only [Nat.cast_mul, Nat.cast_pow]
  rw [hpow, div_mul_eq_div_div,
    div_self (mul_ne_zero hC (mul_ne_zero hC (pow_ne_zero _ hC)))]

/-- The equality of two specified colours is the monochromatic event on their pair. -/
theorem monochromatic_pair_iff [DecidableEq V] (ξ : V → C) (v w : V) :
    monochromatic ξ ({v, w} : Finset V) ↔ ξ v = ξ w := by
  constructor
  · intro h
    exact h (by simp) (by simp)
  · intro h x y hx hy
    have hsame (z : V) (hz : z ∈ ({v, w} : Finset V)) : ξ z = ξ w := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact h
      · rfl
    exact (hsame x hx).trans (hsame y hy).symm

/-- A fixed triple and an outside vertex sharing its colour with a specified other vertex. -/
theorem colouringProbability_triple_and_match_le [DecidableEq V]
    (T : Finset V) (hT : T.card = 3) {z w : V} (hz : z ∉ T) (hwz : w ≠ z) :
    colouringProbability {ξ : V → C | monochromatic ξ T ∧ ξ w = ξ z} ≤
      1 / (Fintype.card C : ℚ) ^ 3 := by
  classical
  by_cases hw : w ∈ T
  · calc
      _ ≤ colouringProbability {ξ : V → C | monochromatic ξ (insert z T)} := by
        apply colouringProbability_mono_event
        intro ξ hξ
        have hsame (x : V) (hx : x ∈ insert z T) : ξ x = ξ w := by
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hξ.2.symm
          · exact hξ.1 hx hw
        intro x y hx hy
        exact (hsame x hx).trans (hsame y hy).symm
      _ = _ := by
        rw [colouringProbability_monochromatic _ ⟨z, Finset.mem_insert_self _ _⟩,
          Finset.card_insert_of_notMem hz, hT]
  · have hd : Disjoint T ({w, z} : Finset V) := by
      apply Finset.disjoint_left.mpr
      intro x hx hpair
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
      rcases hpair with rfl | rfl
      · exact hw hx
      · exact hz hx
    have hevent : {ξ : V → C | monochromatic ξ T ∧ ξ w = ξ z} =
        {ξ : V → C | monochromatic ξ T ∧ monochromatic ξ ({w, z} : Finset V)} := by
      ext ξ
      simp only [Set.mem_ofPred_eq, monochromatic_pair_iff]
    have hp : ({w, z} : Finset V).card = 2 := by simp [hwz]
    rw [hevent, colouringProbability_monochromatic_disjoint T _
      (Finset.card_pos.mp (by omega)) ⟨w, by simp⟩ hd, hT, hp]

/-- The individual witness estimate in condition (iv) of Lemma 2.1. -/
theorem colouringProbability_triple_and_nonsingleton_le [DecidableEq V]
    (T : Finset V) (hT : T.card = 3) {z : V} (hz : z ∉ T) :
    colouringProbability {ξ : V → C | monochromatic ξ T ∧
      ∃ w : V, w ≠ z ∧ ξ w = ξ z} ≤
      (Fintype.card V : ℚ) / (Fintype.card C : ℚ) ^ 3 := by
  classical
  let I := (Finset.univ : Finset V).erase z
  let E : V → Set (V → C) := fun w => {ξ | monochromatic ξ T ∧ ξ w = ξ z}
  have hevent : {ξ : V → C | monochromatic ξ T ∧ ∃ w : V, w ≠ z ∧ ξ w = ξ z} =
      {ξ : V → C | ∃ w ∈ I, ξ ∈ E w} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, I, Finset.mem_erase, Finset.mem_univ, and_true, E]
    constructor
    · rintro ⟨h, w, hw, heq⟩
      exact ⟨w, hw, h, heq⟩
    · rintro ⟨w, hw, h, heq⟩
      exact ⟨h, w, hw, heq⟩
  calc
    _ = colouringProbability {ξ : V → C | ∃ w ∈ I, ξ ∈ E w} := by rw [hevent]
    _ ≤ ∑ w ∈ I, colouringProbability (E w) := colouringProbability_biUnion_le I E
    _ ≤ ∑ _w ∈ I, 1 / (Fintype.card C : ℚ) ^ 3 := by
      apply Finset.sum_le_sum
      intro w hw
      exact colouringProbability_triple_and_match_le T hT hz
        (Finset.mem_erase.mp hw).1
    _ = (I.card : ℚ) / (Fintype.card C : ℚ) ^ 3 := by
      simp [div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right
      (Nat.cast_le.mpr I.card_le_univ) (by positivity)


section GraphWitnesses

variable [DecidableEq V]

/-- A vertex has a singleton colour precisely when no other vertex has its colour. -/
def singletonColourAt (ξ : V → C) (v : V) : Prop :=
  ∀ w : V, ξ w = ξ v → w = v

/-- The neighbours of z that belong to a prescribed set T. -/
noncomputable def neighboursIn (G : SimpleGraph V) (T : Finset V) (z : V) : Finset V := by
  classical
  exact T.filter (G.Adj z)

@[simp] theorem mem_neighboursIn (G : SimpleGraph V) (T : Finset V) (z x : V) :
    x ∈ neighboursIn G T z ↔ x ∈ T ∧ G.Adj z x := by
  classical
  simp [neighboursIn]

theorem neighboursIn_subset (G : SimpleGraph V) (T : Finset V) (z : V) :
    neighboursIn G T z ⊆ T := fun _ hx => (mem_neighboursIn G T z _).mp hx |>.1

/-- The failure of the outside-neighbourhood witness assertion for a fixed
monochromatic triple in condition (iv) of Lemma 2.1. -/
def badTripleWitness (G : SimpleGraph V) (T : Finset V) (ξ : V → C) : Prop :=
  monochromatic ξ T ∧
    ∃ z : V, z ∉ T ∧ (neighboursIn G T z).Nonempty ∧
      ∀ y : V, y ∉ T → neighboursIn G T y = neighboursIn G T z →
        ¬ singletonColourAt ξ y

/-- For a fixed triple, at most eight different subsets need to be represented.
For each realized nonempty subset we fix one outside vertex independently of
the colouring. If that subset has no singleton witness, the fixed vertex
must share its colour with another vertex. -/
theorem colouringProbability_badTripleWitness_le
    (G : SimpleGraph V) (T : Finset V) (hT : T.card = 3) :
    colouringProbability {ξ : V → C | badTripleWitness G T ξ} ≤
      8 * (Fintype.card V : ℚ) / (Fintype.card C : ℚ) ^ 3 := by
  classical
  obtain ⟨v₀, _⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
  let patterns : Finset (Finset V) := T.powerset.filter
    (fun J => J.Nonempty ∧ ∃ z : V, z ∉ T ∧ neighboursIn G T z = J)
  let pick : Finset V → V := fun J =>
    if h : ∃ z : V, z ∉ T ∧ neighboursIn G T z = J then
      Classical.choose h else v₀
  have hpick (J : Finset V) (hJ : J ∈ patterns) :
      pick J ∉ T ∧ neighboursIn G T (pick J) = J := by
    have h := (Finset.mem_filter.mp hJ).2.2
    dsimp only [pick]
    rw [dif_pos h]
    exact Classical.choose_spec h
  let E : Finset V → Set (V → C) := fun J =>
    {ξ | monochromatic ξ T ∧ ∃ w : V, w ≠ pick J ∧ ξ w = ξ (pick J)}
  have hsub : {ξ : V → C | badTripleWitness G T ξ} ⊆
      {ξ : V → C | ∃ J ∈ patterns, ξ ∈ E J} := by
    intro ξ hξ
    obtain ⟨hm, z, hz, hnonempty, hbad⟩ := hξ
    let J := neighboursIn G T z
    have hJ : J ∈ patterns := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_powerset.mpr (neighboursIn_subset G T z),
        hnonempty, z, hz, rfl⟩
    have hns := hbad (pick J) (hpick J hJ).1 (hpick J hJ).2
    have hex : ∃ w : V, w ≠ pick J ∧ ξ w = ξ (pick J) := by
      unfold singletonColourAt at hns
      push Not at hns
      obtain ⟨w, hw, hw'⟩ := hns
      exact ⟨w, hw', hw⟩
    exact ⟨J, hJ, hm, hex⟩
  have hcard : patterns.card ≤ 8 := by
    calc
      _ ≤ T.powerset.card := Finset.card_filter_le _ _
      _ = 8 := by rw [Finset.card_powerset, hT]; norm_num
  calc
    _ ≤ colouringProbability {ξ : V → C | ∃ J ∈ patterns, ξ ∈ E J} :=
      colouringProbability_mono_event hsub
    _ ≤ ∑ J ∈ patterns, colouringProbability (E J) :=
      colouringProbability_biUnion_le patterns E
    _ ≤ ∑ _J ∈ patterns, (Fintype.card V : ℚ) / (Fintype.card C : ℚ) ^ 3 := by
      apply Finset.sum_le_sum
      intro J hJ
      exact colouringProbability_triple_and_nonsingleton_le T hT (hpick J hJ).1
    _ = (patterns.card : ℚ) * ((Fintype.card V : ℚ) /
        (Fintype.card C : ℚ) ^ 3) := by simp [nsmul_eq_mul]
    _ ≤ 8 * ((Fintype.card V : ℚ) / (Fintype.card C : ℚ) ^ 3) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
    _ = _ := by ring

/-- The union bound over all triples for the second assertion of condition (iv).
The constant eight can be replaced by seven by counting nonempty subsets. -/
theorem colouringProbability_exists_badTripleWitness_le (G : SimpleGraph V) :
    colouringProbability {ξ : V → C | ∃ T ∈ (Finset.univ : Finset V).powersetCard 3,
      badTripleWitness G T ξ} ≤
      8 * ((Fintype.card V).choose 3 : ℚ) * (Fintype.card V : ℚ) /
        (Fintype.card C : ℚ) ^ 3 := by
  classical
  let triples := (Finset.univ : Finset V).powersetCard 3
  calc
    _ ≤ ∑ T ∈ triples, colouringProbability {ξ : V → C | badTripleWitness G T ξ} :=
      colouringProbability_biUnion_le triples _
    _ ≤ ∑ _T ∈ triples, 8 * (Fintype.card V : ℚ) / (Fintype.card C : ℚ) ^ 3 := by
      apply Finset.sum_le_sum
      intro T hT
      exact colouringProbability_badTripleWitness_le G T (Finset.mem_powersetCard.mp hT).2
    _ = _ := by
      simp only [triples, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
        nsmul_eq_mul]
      ring

/-- A prescribed triple has a vertex with no neighbour outside the triple. -/
def badTripleNoOutside (G : SimpleGraph V) (T : Finset V) (ξ : V → C) : Prop :=
  monochromatic ξ T ∧ ∃ v ∈ T, ∀ w : V, G.Adj v w → w ∈ T

/-- The first assertion of condition (iv). Fix one neighbour for each
vertex before sampling the colours. A bad triple must contain one of
these fixed adjacent pairs. There are at most n² such triples. -/
theorem colouringProbability_exists_badTripleNoOutside_le
    (G : SimpleGraph V) (hG : G.Connected) [Nontrivial V] :
    colouringProbability {ξ : V → C | ∃ T ∈ (Finset.univ : Finset V).powersetCard 3,
      badTripleNoOutside G T ξ} ≤
      (Fintype.card V : ℚ) ^ 2 / (Fintype.card C : ℚ) ^ 2 := by
  classical
  let p : V → V := fun v =>
    Classical.choose (hG.preconnected.exists_adj_of_nontrivial v)
  have hp (v : V) : G.Adj v (p v) :=
    Classical.choose_spec (hG.preconnected.exists_adj_of_nontrivial v)
  have hne (v : V) : v ≠ p v := fun h => by
    have hh := hp v
    rw [← h] at hh
    exact G.loopless.irrefl v hh
  let I : Finset (V × V) := Finset.univ.filter
    (fun q => q.2 ≠ q.1 ∧ q.2 ≠ p q.1)
  let E : V × V → Set (V → C) := fun q =>
    {ξ | monochromatic ξ ({q.1, p q.1, q.2} : Finset V)}
  have hsub : {ξ : V → C | ∃ T ∈ (Finset.univ : Finset V).powersetCard 3,
      badTripleNoOutside G T ξ} ⊆ {ξ : V → C | ∃ q ∈ I, ξ ∈ E q} := by
    intro ξ hξ
    obtain ⟨T, hT, hm, v, hv, hbad⟩ := hξ
    have hcard := (Finset.mem_powersetCard.mp hT).2
    have hpv : p v ∈ T := hbad (p v) (hp v)
    have hpair : ({v, p v} : Finset V).card = 2 := by simp [hne v]
    obtain ⟨z, hzT, hzpair⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({v, p v} : Finset V)) (t := T) (by omega)
    have hz : z ≠ v ∧ z ≠ p v := by
      simpa using hzpair
    refine ⟨(v, z), by simp [I, hz], ?_⟩
    change monochromatic ξ ({v, p v, z} : Finset V)
    intro a b ha hb
    have hs : ({v, p v, z} : Finset V) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hv
      · exact hpv
      · exact hzT
    exact hm (hs ha) (hs hb)
  have hcard : I.card ≤ Fintype.card V * Fintype.card V := by
    simpa only [Fintype.card_prod] using I.card_le_univ
  calc
    _ ≤ colouringProbability {ξ : V → C | ∃ q ∈ I, ξ ∈ E q} :=
      colouringProbability_mono_event hsub
    _ ≤ ∑ q ∈ I, colouringProbability (E q) := colouringProbability_biUnion_le I E
    _ = ∑ _q ∈ I, 1 / (Fintype.card C : ℚ) ^ 2 := by
      apply Finset.sum_congr rfl
      intro q hq
      have h := (Finset.mem_filter.mp hq).2
      have htriple : ({q.1, p q.1, q.2} : Finset V).card = 3 := by
        simp [hne q.1, h.1.symm, h.2.symm]
      change colouringProbability {ξ : V → C |
        monochromatic ξ ({q.1, p q.1, q.2} : Finset V)} = _
      rw [colouringProbability_monochromatic _
        (Finset.card_pos.mp (by omega)), htriple]
    _ = (I.card : ℚ) / (Fintype.card C : ℚ) ^ 2 := by
      simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (show I.card ≤ (Fintype.card V) ^ 2 from by simpa [pow_two] using hcard)

end GraphWitnesses

end GraphReconstruction
