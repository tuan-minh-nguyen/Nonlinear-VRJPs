/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.FiniteBall
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Initial weights on the outer boundary of a ball

For Proposition 2.2 (`paper/main.tex`, lines 313–323), the outer boundary
of the ball of radius k consists of the vertices at distance k+1 from ρ.
In a connected locally finite infinite graph this set is finite and nonempty.
-/

@[expose] public section

noncomputable section

open SimpleGraph Set

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V}

/-- Maximum of the initial weights on the outer boundary of the ball of
radius k about ρ, as in equation `non-ex` of Proposition 2.2. -/
def boundaryWeight (G : SimpleGraph V) (ρ : V) (ℓ : V → ℝ) (w : ℝ → ℝ) (k : ℕ) : ℝ :=
  sSup ((fun v ↦ w (ℓ v)) '' {v | G.dist ρ v = k + 1})

variable [G.LocallyFinite] [Infinite V]

private lemma exists_dist_eq_succ (hconn : G.Connected) (ρ : V) (k : ℕ) :
    ∃ v, G.dist ρ v = k + 1 := by
  obtain ⟨v, hv⟩ := (finite_setOf_dist_le hconn ρ k).exists_notMem
  have hv' : k < G.dist ρ v := lt_of_not_ge hv
  obtain ⟨p, -⟩ := hconn.exists_walk_length_eq_dist v ρ
  suffices h : ∀ u v, G.Walk u v → k < G.dist ρ u → G.dist ρ v ≤ k →
      ∃ z, G.dist ρ z = k + 1 from h _ _ p hv' (by simp)
  intro u v q
  induction q with
  | nil => intro hu hv; omega
  | @cons x y z hxy q ih =>
    intro hx hz
    rcases le_or_gt (G.dist ρ y) k with hy|hy
    · have h := hconn.dist_triangle (u := ρ) (v := y) (w := x)
      rw [dist_eq_one_iff_adj.mpr hxy.symm] at h
      exact ⟨x, by omega⟩
    · exact ih hy hz

/-- On each boundary the maximum is positive and attained at a vertex. -/
theorem boundaryWeight_spec (hconn : G.Connected) (ρ : V) (ℓ : V → ℝ) (w : ℝ → ℝ)
    (hpos : ∀ v, 0 < w (ℓ v)) (k : ℕ) :
    0 < boundaryWeight G ρ ℓ w k ∧
      (∀ v, G.dist ρ v = k + 1 → w (ℓ v) ≤ boundaryWeight G ρ ℓ w k) ∧
      ∃ v, G.dist ρ v = k + 1 ∧ boundaryWeight G ρ ℓ w k = w (ℓ v) := by
  let A := {v | G.dist ρ v = k + 1}
  have hA : A.Finite :=
    (finite_setOf_dist_le hconn ρ (k+1)).subset fun _ hv ↦ le_of_eq hv
  have ha : A.Nonempty := exists_dist_eq_succ hconn ρ k
  let f := fun v ↦ w (ℓ v)
  have hs : sSup (f '' A) ∈ f '' A := (ha.image f).csSup_mem (hA.image f)
  obtain ⟨v, hv, he⟩ := hs
  refine ⟨(hpos v).trans_eq he, ?_, v, hv, he.symm⟩
  exact fun u hu ↦ le_csSup (hA.image f).bddAbove (mem_image_of_mem f hu)

end NonlinearVRJP
