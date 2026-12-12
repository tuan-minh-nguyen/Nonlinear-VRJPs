/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith

/-!
# Directed spanning forests

In Proposition A.1 of `paper/main.tex`, lines 2330–2357, we orient each tree towards its
root. We record each edge by its initial vertex and the parent of that vertex. We fix the
roots under the parent map and omit their factors in the product of weights.
-/

@[expose] public section

noncomputable section

open Matrix Finset Function

namespace NonlinearVRJP

namespace DirectedForest

variable {V : Type*} [DecidableEq V]

/-- The path from each vertex ends at one of the prescribed roots. -/
def Rooted (S : Finset V) (p : V → V) : Prop := ∀ v, ∃ n : ℕ, p^[n] v ∈ S

/-- The path from `v` reaches `r`. -/
def Reaches (p : V → V) (v r : V) : Prop := ∃ n : ℕ, p^[n] v = r

/-- The signed incidence rows, with a unit row at each root. -/
def parentMatrix (S : Finset V) (p : V → V) : Matrix V V ℝ :=
  .of fun v ↦ if v ∈ S then Pi.single v 1 else Pi.single v 1 - Pi.single (p v) 1

variable [Fintype V] {S : Finset V} {p : V → V}

/-- If a path never visits a root, the determinant vanishes for any choice of root rows. -/
theorem det_zero_of_not_rooted (h : ¬ Rooted S p) (M : Matrix V V ℝ)
    (hM : ∀ v ∉ S, M v = Pi.single v 1 - Pi.single (p v) 1) : M.det = 0 := by
  classical
  by_contra hd
  let x := M⁻¹ *ᵥ (fun _ ↦ (1 : ℝ))
  have hx : M *ᵥ x = fun _ ↦ (1 : ℝ) := by
    dsimp only [x]
    rw [mulVec_mulVec, mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hd),
      one_mulVec]
  let B := univ.filter (fun v ↦ ¬ ∃ n : ℕ, p^[n] v ∈ S)
  obtain ⟨u, hu⟩ := not_forall.mp h
  obtain ⟨v, hv, hmin⟩ := exists_min_image B x ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩⟩
  have hv' := (mem_filter.mp hv).2
  have hp : p v ∈ B := mem_filter.mpr ⟨mem_univ _, by
    rintro ⟨n, hn⟩
    exact hv' ⟨n+1, by rw [iterate_succ_apply]; exact hn⟩⟩
  have hrow := congrFun hx v
  change M v ⬝ᵥ x = 1 at hrow
  rw [hM v (fun hvS ↦ hv' ⟨0, hvS⟩), sub_dotProduct, single_dotProduct, single_dotProduct,
    one_mul, one_mul] at hrow
  linarith [hmin _ hp]

/-- Ordering vertices by distance to the roots, we have a triangular matrix with diagonal one. -/
theorem det_parentMatrix (h : Rooted S p) : (parentMatrix S p).det = 1 := by
  classical
  let d := fun v ↦ Nat.find (h v)
  have hlt (v) (hv : v ∉ S) : d (p v) < d v := by
    have hs : p^[d v] v ∈ S := Nat.find_spec (h v)
    cases he : d v with
    | zero => rw [he] at hs; exact (hv hs).elim
    | succ n =>
      rw [he, iterate_succ_apply] at hs
      exact Nat.lt_succ_of_le (Nat.find_min' (h (p v)) hs)
  have diag (v) : parentMatrix S p v v = 1 := by
    by_cases hv : v ∈ S
    · simp [parentMatrix, hv]
    have ne : v ≠ p v := fun e ↦ (hlt v hv).ne (congrArg d e.symm)
    simp [parentMatrix, hv, ne]
  have off {v u} (hne : v ≠ u) (hn : parentMatrix S p v u ≠ 0) : d u < d v := by
    by_cases hv : v ∈ S
    · simp [parentMatrix, hv, Ne.symm hne] at hn
    by_cases he : u = p v
    · exact he.symm ▸ hlt v hv
    simp [parentMatrix, hv, he, Ne.symm hne] at hn
  rw [det_apply, Fintype.sum_eq_single (1 : Equiv.Perm V)]
  · simp [diag]
  intro σ hσ
  suffices ∏ v, parentMatrix S p (σ v) v = 0 by rw [this, smul_zero]
  by_contra hprod
  have hn : ∀ v, parentMatrix S p (σ v) v ≠ 0 := fun v hv ↦
    hprod (Finset.prod_eq_zero (mem_univ v) hv)
  obtain ⟨v, hv⟩ : ∃ v, σ v ≠ v := by
    by_contra! he
    exact hσ (Equiv.ext he)
  have hs : ∑ u, d u < ∑ u, d (σ u) := sum_lt_sum (fun u _ ↦ by
    by_cases hu : σ u = u
    · exact le_of_eq (congrArg d hu.symm)
    exact (off hu (hn u)).le) ⟨v, mem_univ _, off hv (hn v)⟩
  exact hs.ne (Equiv.sum_comp σ d).symm

end DirectedForest

end NonlinearVRJP
