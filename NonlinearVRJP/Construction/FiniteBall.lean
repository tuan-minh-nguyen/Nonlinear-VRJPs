/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Countable

/-!
# Finite balls in a connected locally finite graph

For the construction in `paper/main.tex`, lines 225–227, we need a single event of
probability one on which all directed edges have the required clock properties.
We first show that the vertex set is countable.
-/

public section

open SimpleGraph

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- The closed ball of radius `r` about `ρ` is finite. -/
theorem finite_setOf_dist_le (hconn : G.Connected) (ρ : V) (r : ℕ) :
    {v | G.dist ρ v ≤ r}.Finite := by
  induction r generalizing ρ with
  | zero =>
    refine (Set.finite_singleton ρ).subset fun v hv ↦ ?_
    exact ((hconn.dist_eq_zero_iff).mp (Nat.eq_zero_of_le_zero hv)).symm
  | succ r ih =>
    have hf : (⋃ u ∈ G.neighborSet ρ, {v | G.dist u v ≤ r}).Finite :=
      (G.neighborSet ρ).toFinite.biUnion fun u _ ↦ ih u
    refine ((Set.finite_singleton ρ).union hf).subset fun v hv ↦ ?_
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist ρ v
    have hlen : p.length ≤ r + 1 := hp.le.trans hv
    cases p with
    | nil => exact Or.inl rfl
    | cons ha q =>
      exact Or.inr (Set.mem_biUnion ha ((dist_le q).trans (Nat.le_of_succ_le_succ hlen)))

/-- A connected locally finite graph has at most countably many vertices. -/
theorem countable_of_connected (hconn : G.Connected) : Countable V := by
  obtain ⟨ρ⟩ := hconn.nonempty
  have hc := Set.countable_iUnion fun r ↦ (finite_setOf_dist_le hconn ρ r).countable
  apply Set.countable_univ_iff.mp
  exact hc.mono fun v _ ↦ Set.mem_iUnion.mpr ⟨G.dist ρ v, le_refl (G.dist ρ v)⟩

end NonlinearVRJP
