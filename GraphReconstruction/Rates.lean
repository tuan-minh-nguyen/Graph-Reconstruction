module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Notation
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Estimates at the colour threshold

We study the bound in Lemma 2.1 and the variance estimate in §§3.2–3.3 of
*The colour threshold for graph reconstruction from a random walk*. The graph has `n`
vertices and `m` is the number of colours, or the sequence of colour counts in the limit
statements. Both estimates are controlled by the ratio `m / n ^ (4 / 3 : ℝ)`.
-/

public section

open Filter Topology

namespace GraphReconstruction

private theorem scale_pow_three {n : ℝ} (hn : 0 ≤ n) :
    (n ^ (4 / 3 : ℝ)) ^ 3 = n ^ 4 := by
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hn]
  norm_num

private theorem upper_rate_le {n m : ℝ} (hn : 1 ≤ n) (hm : 0 ≤ m) :
    n / m + n ^ 2 / m ^ (3 / 2 : ℝ) + n ^ 4 / m ^ 3 ≤
      (m / n ^ (4 / 3 : ℝ))⁻¹ + ((m / n ^ (4 / 3 : ℝ))⁻¹) ^ (3 / 2 : ℝ) +
        ((m / n ^ (4 / 3 : ℝ))⁻¹) ^ 3 := by
  have hn₀ : 0 ≤ n := zero_le_one.trans hn
  have h₁ : n ≤ n ^ (4 / 3 : ℝ) := by
    calc
      n = n ^ (1 : ℝ) := (Real.rpow_one n).symm
      _ ≤ n ^ (4 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have h₂ : (n ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) = n ^ 2 := by
    rw [← Real.rpow_mul hn₀]
    norm_num
  rw [inv_div, Real.div_rpow (Real.rpow_nonneg hn₀ _) hm, h₂, div_pow, scale_pow_three hn₀]
  exact add_le_add (add_le_add (div_le_div_of_nonneg_right h₁ hm) le_rfl) le_rfl

private theorem lower_rate_le {n m : ℝ} (hn : 1 ≤ n) (hm : 0 ≤ m) :
    m / n ^ 2 + m ^ 2 / n ^ 3 + m ^ 3 / n ^ 4 ≤
      m / n ^ (4 / 3 : ℝ) + (m / n ^ (4 / 3 : ℝ)) ^ 2 + (m / n ^ (4 / 3 : ℝ)) ^ 3 := by
  have hn₀ : 0 ≤ n := zero_le_one.trans hn
  have hscale : 0 < n ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hn) _
  have h₁ : n ^ (4 / 3 : ℝ) ≤ n ^ 2 := by
    rw [← Real.rpow_natCast _ 2]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have h₂ : (n ^ (4 / 3 : ℝ)) ^ 2 ≤ n ^ 3 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn₀, ← Real.rpow_natCast _ 3]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  rw [div_pow, div_pow, scale_pow_three hn₀]
  exact add_le_add (add_le_add (div_le_div_of_nonneg_left hm hscale h₁)
    (div_le_div_of_nonneg_left (pow_nonneg hm 2) (pow_pos hscale 2) h₂)) le_rfl

/-- The sum in the colouring bound of Lemma 2.1 tends to zero above the colour threshold. -/
theorem upper_rate_tendsto_zero (m : ℕ → ℕ+)
    (h : Tendsto (fun n : ℕ => ((m n : ℕ) : ℝ) / (n : ℝ) ^ (4 / 3 : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ => (n : ℝ) / (m n : ℕ) +
      (n : ℝ) ^ 2 / ((m n : ℕ) : ℝ) ^ (3 / 2 : ℝ) +
      (n : ℝ) ^ 4 / ((m n : ℕ) : ℝ) ^ 3) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => (((m n : ℕ) : ℝ) / (n : ℝ) ^ (4 / 3 : ℝ))⁻¹)
      atTop (𝓝 0) := tendsto_inv_atTop_zero.comp h
  have hthreehalves := hinv.rpow_const_nhds_zero (show 0 < (3 / 2 : ℝ) by norm_num)
  have hsum := (hinv.add hthreehalves).add (hinv.pow 3)
  simp only [zero_add, zero_pow (by decide : 3 ≠ 0)] at hsum
  refine squeeze_zero' (.of_forall fun n => ?_) ?_ hsum
  · positivity
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact upper_rate_le (Nat.one_le_cast.mpr hn) (Nat.cast_nonneg _)

/-- The sum in the variance estimate of §3.2 is uniformly bounded for `m ≤ B * n ^ (4 / 3)`. -/
theorem lower_rate_le_of_le {n m B : ℝ} (hn : 1 ≤ n) (hm : 0 ≤ m)
    (h : m ≤ B * n ^ (4 / 3 : ℝ)) :
    m / n ^ 2 + m ^ 2 / n ^ 3 + m ^ 3 / n ^ 4 ≤ B + B ^ 2 + B ^ 3 := by
  have hs : 0 < n ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hn) _
  have hratio := (div_le_iff₀ hs).mpr h
  have hratio₀ := div_nonneg hm hs.le
  exact (lower_rate_le hn hm).trans
    (add_le_add (add_le_add hratio (pow_le_pow_left₀ hratio₀ hratio 2))
      (pow_le_pow_left₀ hratio₀ hratio 3))

/-- The sum in the variance estimate of §3.2 tends to zero below the colour threshold. -/
theorem lower_rate_tendsto_zero (m : ℕ → ℕ+)
    (h : Tendsto (fun n : ℕ => ((m n : ℕ) : ℝ) / (n : ℝ) ^ (4 / 3 : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ((m n : ℕ) : ℝ) / (n : ℝ) ^ 2 +
      ((m n : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ 3 + ((m n : ℕ) : ℝ) ^ 3 / (n : ℝ) ^ 4)
      atTop (𝓝 0) := by
  have hsum := (h.add (h.pow 2)).add (h.pow 3)
  simp only [zero_add, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0)] at hsum
  refine squeeze_zero' (.of_forall fun n => ?_) ?_ hsum
  · positivity
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact lower_rate_le (Nat.one_le_cast.mpr hn) (Nat.cast_nonneg _)

/-- The square root of the variance bound in §3.3 tends to zero below the colour threshold. -/
theorem sqrt_lower_rate_tendsto_zero (m : ℕ → ℕ+)
    (h : Tendsto (fun n : ℕ => ((m n : ℕ) : ℝ) / (n : ℝ) ^ (4 / 3 : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => Real.sqrt (((m n : ℕ) : ℝ) / (n : ℝ) ^ 2 +
      ((m n : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ 3 + ((m n : ℕ) : ℝ) ^ 3 / (n : ℝ) ^ 4))
      atTop (𝓝 0) := by
  simp only [Real.sqrt_eq_rpow]
  exact (lower_rate_tendsto_zero m h).rpow_const_nhds_zero (by norm_num)

end GraphReconstruction
