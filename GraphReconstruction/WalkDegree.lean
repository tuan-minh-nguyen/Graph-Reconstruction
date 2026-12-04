module

public import GraphReconstruction.ObservationLaw
import Mathlib.Tactic

/-!
# Elementary degrees and adjacency indicators for the graph walk

These graph-theoretic notions are independent of the ergodic theorem.
-/

@[expose] public section

open Finset Function
open scoped BigOperators Matrix

namespace GraphReconstruction

variable {n : ℕ} [Nontrivial (Fin n)]

noncomputable def walkDegree (G : RootedGraph n) (v : Fin n) : ℝ :=
  (walkNeighbours G v).card

noncomputable def walkEdgeIndicator (G : RootedGraph n) (u v : Fin n) : ℝ :=
  @ite ℝ (G.graph.val.Adj u v) (Classical.propDecidable _) 1 0

theorem walkDegree_ge_one (G : RootedGraph n) (v : Fin n) : 1 ≤ walkDegree G v := by
  unfold walkDegree
  exact_mod_cast (walkNeighbours_nonempty G v).card_pos

theorem walkDegree_pos (G : RootedGraph n) (v : Fin n) : 0 < walkDegree G v :=
  zero_lt_one.trans_le (walkDegree_ge_one G v)

theorem walkEdgeIndicator_nonneg (G : RootedGraph n) (u v : Fin n) :
    0 ≤ walkEdgeIndicator G u v := by
  classical
  unfold walkEdgeIndicator
  split_ifs <;> norm_num

theorem walkEdgeIndicator_symm (G : RootedGraph n) (u v : Fin n) :
    walkEdgeIndicator G u v = walkEdgeIndicator G v u := by
  classical
  unfold walkEdgeIndicator
  rw [G.graph.val.adj_comm u v]

theorem walkEdgeIndicator_sum (G : RootedGraph n) (u : Fin n) :
    ∑ v : Fin n, walkEdgeIndicator G u v = walkDegree G u := by
  classical
  unfold walkEdgeIndicator walkDegree
  rw [← Finset.sum_filter]
  simp [walkNeighbours, nsmul_eq_mul]

end GraphReconstruction
