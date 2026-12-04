module

public import GraphReconstruction.DeterministicReconstruction
public import GraphReconstruction.UpperBoundRisk
public import GraphReconstruction.LowerThreshold
import Mathlib.Tactic

/-!
# Theorem 1.1

We assemble the finite upper and lower bounds for the actual minimax
risk in Definition 1. The upper bound uses the complete deterministic
short-word reconstruction theorem; neither an ergodic theorem nor the
deterministic reconstruction assertion is assumed.
-/

@[expose] public section

open Filter Topology

namespace GraphReconstruction

theorem graphReconstructionRisk_upper (n : ℕ) [Nontrivial (Fin n)]
    (m : ℕ+) (hn : 3≤n) :
    graphReconstructionRisk n m ≤
      12*((n:ℝ)/(m:ℕ)+(n:ℝ)^2/((m:ℕ):ℝ)^(3/2:ℝ)+(n:ℝ)^4/((m:ℕ):ℝ)^3) :=
  graphReconstructionRisk_le_of_shortWordData hn (shortWordDataDeterminesGraph n m)

/-- Quantitative upper bound for the risk, with the finite extension
at vertex counts below two. -/
theorem graphReconstructionRiskAt_upper (n : ℕ) (m : ℕ+) (hn : 3≤n) :
    graphReconstructionRiskAt n m ≤
      12*((n:ℝ)/(m:ℕ)+(n:ℝ)^2/((m:ℕ):ℝ)^(3/2:ℝ)+(n:ℝ)^4/((m:ℕ):ℝ)^3) := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rw [graphReconstructionRiskAt_eq]
  exact graphReconstructionRisk_upper n m hn

/-- Sufficiency of the colour threshold. -/
theorem risk_tendsto_zero_of_scale_tendsto_atTop (m : ℕ → ℕ+)
    (h : Tendsto (fun n : ℕ => ((m n:ℕ):ℝ)/(n:ℝ)^(4/3:ℝ)) atTop atTop) :
    Tendsto (fun n => graphReconstructionRiskAt n (m n)) atTop (𝓝 0) := by
  have hu := (upper_rate_tendsto_zero m h).const_mul 12
  simp only [mul_zero] at hu
  apply squeeze_zero' (.of_forall fun n => (graphReconstructionRiskAt_mem_Icc n (m n)).1) _ hu
  filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
  exact graphReconstructionRiskAt_upper n (m n) hn

/-- The first assertion of Theorem 1.1: vanishing minimax error is
equivalent to the colour count growing faster than n^(4/3). -/
theorem colourThreshold_iff (m : ℕ → ℕ+) :
    Tendsto (fun n => graphReconstructionRiskAt n (m n)) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => ((m n:ℕ):ℝ)/(n:ℝ)^(4/3:ℝ)) atTop atTop :=
  ⟨scale_tendsto_atTop_of_risk_tendsto_zero m,risk_tendsto_zero_of_scale_tendsto_atTop m⟩

/-- Both assertions of Theorem 1.1, for every sequence of positive
integer colour counts. -/
theorem colourThreshold (m : ℕ → ℕ+) :
    (Tendsto (fun n => graphReconstructionRiskAt n (m n)) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => ((m n:ℕ):ℝ)/(n:ℝ)^(4/3:ℝ)) atTop atTop) ∧
    (Tendsto (fun n : ℕ => ((m n:ℕ):ℝ)/(n:ℝ)^(4/3:ℝ)) atTop (𝓝 0) →
      Tendsto (fun n => graphReconstructionRiskAt n (m n)) atTop (𝓝 1)) :=
  ⟨colourThreshold_iff m,graphReconstructionRiskAt_tendsto_one m⟩

end GraphReconstruction
