module

public import GraphReconstruction.SmallClassRecovery
import Mathlib.Tactic

/-!
# Algebraic degree matching for classes of size two

We recover the two degrees from the total degree and the weighted
singleton-neighbour intersections, up to a permutation preserving the
singleton-neighbour subsets.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace GraphReconstruction

section DegreeMatching

variable {U I : Type*} [Fintype U] [DecidableEq U]

private theorem weightedIntersection_singleton_self (w : U → ℝ) (u : U) :
    weightedIntersection w {u} {u}=w u := by
  classical
  unfold weightedIntersection
  rw [Finset.sum_eq_single u]
  · simp
  · intro v _ hv
    simp [hv]
  · simp

/-- A permutation of a two-element ground set preserving all the prescribed
subsets can match its two degrees whenever the observed degree sum and
weighted intersection entries agree, provided one subset is nonempty. -/
theorem two_vertex_degree_alignment
    (hU : Fintype.card U=2) (S : I → Finset U)
    (hS : ∃ i, (S i).Nonempty)
    (d d' : U → ℝ) (hd : ∀ u, 0<d u) (hd' : ∀ u, 0<d' u)
    (hs : (∑ u, d u)=∑ u, d' u)
    (hw : ∀ i j, weightedIntersection (fun u => (d u)⁻¹) (S i) (S j)=
      weightedIntersection (fun u => (d' u)⁻¹) (S i) (S j)) :
    ∃ e : Equiv.Perm U, (∀ i u, u∈S i ↔ e u∈S i) ∧ ∀ u, d u=d' (e u) := by
  classical
  obtain ⟨u,v,huv,huvSet⟩ := Finset.card_eq_two.mp
    (show (Finset.univ : Finset U).card=2 by simpa using hU)
  have hall (w : U) : w=u ∨ w=v := by
    have h : w∈(Finset.univ : Finset U) := Finset.mem_univ _
    simpa [huvSet] using h
  have hsum : d u+d v=d' u+d' v := by
    simpa only [huvSet,Finset.sum_pair huv] using hs
  by_cases hsingle : ∃ i, (S i).card=1
  · obtain ⟨i,hi⟩ := hsingle
    obtain ⟨w,he⟩ := Finset.card_eq_one.mp hi
    have hrec := hw i i
    rw [he,weightedIntersection_singleton_self,weightedIntersection_singleton_self] at hrec
    have hwdeg : d w=d' w := inv_injective hrec
    have hallDeg (x : U) : d x=d' x := by
      rcases hall w with rfl | rfl <;> rcases hall x with rfl | rfl <;>
        linarith only [hsum,hwdeg]
    exact ⟨Equiv.refl _,fun _ _ => Iff.rfl,hallDeg⟩
  · have hsets (i : I) : S i=∅ ∨ S i=Finset.univ := by
      have hcard : (S i).card ≤ 2 := (S i).card_le_univ.trans (by omega)
      have hne : (S i).card≠1 := fun h => hsingle ⟨i,h⟩
      rcases (show (S i).card=0 ∨ (S i).card=2 by omega) with h0|h2
      · exact Or.inl (Finset.card_eq_zero.mp h0)
      · exact Or.inr (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [h2,hU]))
    obtain ⟨i,hi⟩ := hS
    have he : S i=Finset.univ := (hsets i).resolve_left (fun h => by simp [h] at hi)
    have hrec := hw i i
    rw [he] at hrec
    simp [weightedIntersection,huvSet,Finset.sum_pair huv] at hrec
    rcases degree_pair_unique (hd u) (hd v) (hd' u) (hd' v) hsum hrec with h|h
    · refine ⟨Equiv.refl _,fun _ _ => Iff.rfl,?_⟩
      intro w
      rcases hall w with rfl|rfl
      · exact h.1
      · exact h.2
    · refine ⟨Equiv.swap u v,?_,?_⟩
      · intro j w
        rcases hsets j with hj|hj <;> simp [hj]
      · intro w
        rcases hall w with rfl|rfl
        · simpa using h.1
        · simpa using h.2

end DegreeMatching

end GraphReconstruction
