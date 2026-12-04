module

public import GraphReconstruction.FamilySwitchLaw
public import GraphReconstruction.Rates
import Mathlib.Tactic

/-!
# Asymptotic lower bounds in Theorem 1.1

We choose the four balanced type sizes and an interval of admissible
switching parameters. We prove both lower-bound implications of the
main theorem from the finite minimax comparisons. For the limit-one
result, we fix the number L of distinct graphs first and then let L
increase after taking the limit in n.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace GraphReconstruction

/-- Extend the minimax risk to the finitely many vertex counts where the
simple random walk with a nonzero degree at each vertex is not defined. -/
noncomputable def graphReconstructionRiskAt (n : ℕ) (m : ℕ+) : ℝ :=
  if h : 2 ≤ n then
    @graphReconstructionRisk n (Fin.nontrivial_iff_two_le.mpr h) m
  else 0

theorem graphReconstructionRiskAt_eq (n : ℕ) [Nontrivial (Fin n)] (m : ℕ+) :
    graphReconstructionRiskAt n m = graphReconstructionRisk n m := by
  unfold graphReconstructionRiskAt
  rw [dif_pos (Fin.nontrivial_iff_two_le.mp inferInstance)]

theorem graphReconstructionRiskAt_mem_Icc (n : ℕ) (m : ℕ+) :
    graphReconstructionRiskAt n m ∈ Set.Icc (0:ℝ) 1 := by
  by_cases h : 2 ≤ n
  · letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr h
    letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    letI : Nonempty (RootedGraph n) :=
      ⟨⟨⟨⊤,SimpleGraph.connected_top⟩,⟨0,by omega⟩⟩⟩
    rw [graphReconstructionRiskAt_eq]
    exact graphReconstructionRisk_mem_Icc m
  · rw [graphReconstructionRiskAt,dif_neg h]
    exact ⟨le_rfl,zero_le_one⟩

/-- The four type sizes differ by at most one and sum to n-6. -/
def balancedTypeSizes (n : ℕ) (i : Fin 4) : ℕ :=
  (n-6)/4 + if i.val < (n-6)%4 then 1 else 0

theorem balancedTypeSizes_ge (n : ℕ) (i : Fin 4) :
    (n-6)/4 ≤ balancedTypeSizes n i := by
  unfold balancedTypeSizes
  omega

theorem balancedTypeSizes_sum (n : ℕ) (hn : 6 ≤ n) :
    6 + ∑ i : Fin 4, balancedTypeSizes n i = n := by
  have hmod : (n-6)%4 < 4 := Nat.mod_lt _ (by decide)
  have hdiv := Nat.mod_add_div (n-6) 4
  rw [Fin.sum_univ_four]
  unfold balancedTypeSizes
  change 6 + ((n-6)/4 + (if 0 < (n-6)%4 then 1 else 0) +
    ((n-6)/4 + (if 1 < (n-6)%4 then 1 else 0)) +
    ((n-6)/4 + (if 2 < (n-6)%4 then 1 else 0)) +
    ((n-6)/4 + (if 3 < (n-6)%4 then 1 else 0))) = n
  split_ifs <;> omega

/-- The first switching parameter is the ceiling of one quarter of the
smallest type size. -/
def firstFamilyParameter (n : ℕ) : ℕ := ((n-6)/4+3)/4

private theorem family_interval_parameters (n L : ℕ)
    (hL : 0 < L) (hn : 100*(L+1) ≤ n) :
    (∀ i : Fin 4, 2 ≤ balancedTypeSizes n i) ∧
    (∀ t : ℕ, firstFamilyParameter n ≤ t → t < firstFamilyParameter n + L →
      ∀ i : Fin 4, t < balancedTypeSizes n i-t) ∧
    (∀ t : ℕ, firstFamilyParameter n ≤ t → t < firstFamilyParameter n + L →
      ∀ i : Fin 4, (n:ℝ)/20 ≤ ((balancedTypeSizes n i-t:ℕ):ℝ)) ∧
    (n:ℝ)/20 ≤ (firstFamilyParameter n:ℝ) := by
  have hq (i : Fin 4) := balancedTypeSizes_ge n i
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have := hq i
    omega
  · intro t ht ht' i
    have := hq i
    unfold firstFamilyParameter at ht ht'
    omega
  · intro t ht ht' i
    have := hq i
    unfold firstFamilyParameter at ht ht'
    have hn' : n ≤ 20*(balancedTypeSizes n i-t) := by omega
    have hreal : (n:ℝ) ≤ 20*((balancedTypeSizes n i-t:ℕ):ℝ) := by exact_mod_cast hn'
    linarith only [hreal]
  · have hn' : n ≤ 20*firstFamilyParameter n := by
      unfold firstFamilyParameter
      omega
    have hreal : (n:ℝ) ≤ 20*(firstFamilyParameter n:ℝ) := by exact_mod_cast hn'
    linarith only [hreal]

/-- Quantitative lower bound from two consecutive members of the family. -/
theorem graphReconstructionRiskAt_two_graphs (n : ℕ) (m : ℕ+) (hn : 300 ≤ n) :
    1/(4*(1+selectionVarianceBound (m:ℕ) ((n:ℝ)/20))) ≤
      graphReconstructionRiskAt n m := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rw [graphReconstructionRiskAt_eq]
  let k := balancedTypeSizes n
  let t := firstFamilyParameter n
  have hp := family_interval_parameters n 2 (by decide) (by omega)
  have hsize : ∀ i : Fin 4, t+1 < k i-(t+1) :=
    hp.2.1 (t+1) (by dsimp [t]; omega) (by dsimp [t]; omega)
  have hk (i : Fin 4) : t+1 ≤ k i := by have := hsize i; omega
  have hplus : ∀ i : Fin 4, (n:ℝ)/20 ≤ ((k i-t:ℕ):ℝ) :=
    hp.2.2.1 t le_rfl (by dsimp [t]; omega)
  have hminus : (n:ℝ)/20 ≤ ((t+1:ℕ):ℝ) :=
    hp.2.2.2.trans (by exact_mod_cast Nat.le_succ t)
  exact graphReconstructionRisk_ge_family (m := m) k t hk hsize
    (balancedTypeSizes_sum n (by omega)) (by positivity) hplus hminus

/-- Quantitative lower bound from any fixed number L of consecutive graphs. -/
theorem graphReconstructionRiskAt_many_graphs (n L : ℕ) (m : ℕ+)
    (hL : 0 < L) (hn : 100*(L+1) ≤ n) :
    1-1/(L:ℝ)-2*(L:ℝ)*Real.sqrt (selectionVarianceBound (m:ℕ) ((n:ℝ)/20)) ≤
      graphReconstructionRiskAt n m := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rw [graphReconstructionRiskAt_eq]
  have hp := family_interval_parameters n L hL hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact graphReconstructionRisk_ge_family_interval (m := m)
    (balancedTypeSizes n) (firstFamilyParameter n) L hL
    (balancedTypeSizes_sum n (by omega)) hp.1 hp.2.1 (by positivity)
    hp.2.2.1 hp.2.2.2

private theorem selectionVarianceBound_le_rate (n m : ℝ)
    (hn : 0 < n) (hm : 0 ≤ m) :
    selectionVarianceBound m (n/20) ≤
      160000*(m/n^2 + m^2/n^3 + m^3/n^4) := by
  have h : selectionVarianceBound m (n/20) =
      2400*m/n^2 + 32000*m^2/n^3 + 160000*m^3/n^4 := by
    unfold selectionVarianceBound
    field_simp [ne_of_gt hn] <;> ring
  rw [h]
  have h₁ : 0 ≤ m/n^2 := by positivity
  have h₂ : 0 ≤ m^2/n^3 := by positivity
  have he : 2400*m/n^2 + 32000*m^2/n^3 + 160000*m^3/n^4 =
      2400*(m/n^2) + 32000*(m^2/n^3) + 160000*(m^3/n^4) := by ring
  rw [he]
  linarith only [h₁,h₂]

/-- The uniform positive lower bound on every bounded-threshold regime. -/
theorem graphReconstructionRiskAt_ge_of_le_scale
    (n : ℕ) (m : ℕ+) (hn : 300 ≤ n) {B : ℝ} (hB : 0 ≤ B)
    (h : ((m:ℕ):ℝ) ≤ B*(n:ℝ)^(4/3:ℝ)) :
    1/(4*(1+160000*(B+B^2+B^3))) ≤ graphReconstructionRiskAt n m := by
  have h₁ : selectionVarianceBound (m:ℕ) ((n:ℝ)/20) ≤
      160000*(((m:ℕ):ℝ)/(n:ℝ)^2 + ((m:ℕ):ℝ)^2/(n:ℝ)^3 +
        ((m:ℕ):ℝ)^3/(n:ℝ)^4) :=
    selectionVarianceBound_le_rate _ _ (by positivity) (by positivity)
  have h₂ := lower_rate_le_of_le (n := (n:ℝ)) (m := ((m:ℕ):ℝ))
    (B := B) (by exact_mod_cast (show 1≤n by omega)) (by positivity) h
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num : 0 ≤ (160000:ℝ)))
  have hpos : 0 < 4*(1+selectionVarianceBound (m:ℕ) ((n:ℝ)/20)) := by
    unfold selectionVarianceBound
    positivity
  exact (one_div_le_one_div_of_le hpos (by linarith only [h₃])).trans
    (graphReconstructionRiskAt_two_graphs n m hn)

/-- Necessity of the colour threshold. -/
theorem scale_tendsto_atTop_of_risk_tendsto_zero (m : ℕ → ℕ+)
    (h : Tendsto (fun n => graphReconstructionRiskAt n (m n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ((m n:ℕ):ℝ)/(n:ℝ)^(4/3:ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  let B' : ℝ := max B 1
  let c : ℝ := 1/(4*(1+160000*(B'+B'^2+B'^3)))
  have hB' : 0 ≤ B' := zero_le_one.trans (le_max_right B 1)
  have hc : 0 < c := by dsimp [c]; positivity
  filter_upwards [eventually_ge_atTop (300:ℕ), (tendsto_order.1 h).2 c hc] with n hn hr
  by_contra hn'
  have hn'' : ((m n:ℕ):ℝ)/(n:ℝ)^(4/3:ℝ) ≤ B' :=
    (le_of_lt (lt_of_not_ge hn')).trans (le_max_left B 1)
  have hscale : 0 < (n:ℝ)^(4/3:ℝ) := by positivity
  have hle := (div_le_iff₀ hscale).mp hn''
  have hl := graphReconstructionRiskAt_ge_of_le_scale n (m n) hn hB' hle
  exact (not_lt_of_ge hl) hr

private theorem varianceBound_tendsto_zero (m : ℕ → ℕ+)
    (h : Tendsto (fun n : ℕ => ((m n:ℕ):ℝ)/(n:ℝ)^(4/3:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => selectionVarianceBound (m n:ℕ) ((n:ℝ)/20)) atTop (𝓝 0) := by
  have hr := (lower_rate_tendsto_zero m h).const_mul (160000 : ℝ)
  simp only [mul_zero] at hr
  refine squeeze_zero' (.of_forall fun n => ?_) ?_ hr
  · unfold selectionVarianceBound
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact selectionVarianceBound_le_rate _ _ (by positivity) (by positivity)

/-- The minimax error tends to one below the colour threshold. -/
theorem graphReconstructionRiskAt_tendsto_one (m : ℕ → ℕ+)
    (h : Tendsto (fun n : ℕ => ((m n:ℕ):ℝ)/(n:ℝ)^(4/3:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => graphReconstructionRiskAt n (m n)) atTop (𝓝 1) := by
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp (varianceBound_tendsto_zero m h)
  simp only [Real.sqrt_zero] at hs
  apply tendsto_order.2
  constructor
  · intro a ha
    have he : 0 < 1-a := by linarith
    obtain ⟨L,hL⟩ := exists_nat_gt (max 1 (2/(1-a)))
    have hL' : 0 < L := by
      have hh : (1:ℝ) < L := (le_max_left _ _).trans_lt hL
      exact_mod_cast (show (0:ℝ)<L by linarith)
    have hLreal : 0 < (L:ℝ) := Nat.cast_pos.mpr hL'
    have hsmall : 1/(L:ℝ) < (1-a)/2 := by
      have hh := (le_max_right 1 (2/(1-a))).trans_lt hL
      have hh' := (div_lt_iff₀ he).mp hh
      apply (div_lt_iff₀ hLreal).mpr
      linarith only [hh']
    have hδ : 0 < (1-a)/(4*(L:ℝ)) := by positivity
    filter_upwards [eventually_ge_atTop (100*(L+1)),
      (tendsto_order.1 hs).2 _ hδ] with n hn hsn
    have hl := graphReconstructionRiskAt_many_graphs n L (m n) hL' hn
    simp only [Function.comp_apply] at hsn
    have hsn' := (lt_div_iff₀ (show 0 < 4*(L:ℝ) by positivity)).mp hsn
    linarith only [hl,hsmall,hsn']
  · intro a ha
    exact .of_forall fun n => (graphReconstructionRiskAt_mem_Icc n (m n)).2.trans_lt ha

end GraphReconstruction
