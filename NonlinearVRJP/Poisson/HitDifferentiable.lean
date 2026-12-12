/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Differentiability of the solutions of the Dirichlet problems

For the derivatives in Lemmas 5.4 and 5.6 (`paper/main.tex`, lines 877–878,
1001–1003 and 1301–1302), we regard the solution with boundary vertex `i`
as a function of all the jump rates. The operator of this problem is affine
in the rates and invertible whenever all the rates are positive.
-/

@[expose] public section

noncomputable section

open Finset

namespace NonlinearVRJP.Poisson

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- We extend the solution to all rate vectors, with value zero whenever
the operator of the Dirichlet problem is singular. -/
def hitAt (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℝ) (i : V) : V → ℝ :=
  Ring.inverse (LinearMap.toContinuousLinearMap (bvpMap (G := G) r i))
    (fun k ↦ if k = i then 0 else 1)

variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem isUnit_bvpMap (hconn : G.Connected) {r : V → ℝ} (hr : ∀ v, 0 < r v)
    (i : V) : IsUnit (LinearMap.toContinuousLinearMap (bvpMap (G := G) r i)) := by
  have hinj : Function.Injective (bvpMap (G := G) r i) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    refine eq_zero_of_gen_eq_zero hconn hr (j := i) ?_ fun k hk ↦ ?_
    · simpa [bvpMap] using congrFun hx i
    · simpa [bvpMap, hk] using congrFun hx k
  have hu : IsUnit (bvpMap (G := G) r i) := (Module.End.isUnit_iff _).mpr
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact hu.map (Module.End.toContinuousLinearMap (𝕜 := ℝ) (V → ℝ))

/-- At positive rates we recover the solution with the prescribed boundary value. -/
theorem hitAt_eq_hit (hconn : G.Connected) {r : V → ℝ} (hr : ∀ v, 0 < r v) (i : V) :
    hitAt G r i = hit hconn hr i := by
  let T := LinearMap.toContinuousLinearMap (bvpMap (G := G) r i)
  have hT : T (hit hconn hr i) = fun k ↦ if k = i then 0 else 1 := by
    funext k
    by_cases hk : k = i
    · subst k
      simp [T, bvpMap, hit_self]
    · simp [T, bvpMap, hk, gen_hit hconn hr i k hk]
  change Ring.inverse T _ = _
  rw [← hT, ← mul_apply_eq_comp, Ring.inverse_mul_cancel T
    (isUnit_bvpMap hconn hr i), one_apply_eq_self]

private theorem contDiffAt_bvpMap (r : V → ℝ) (i : V) :
    ContDiffAt ℝ 1 (fun s ↦ LinearMap.toContinuousLinearMap (bvpMap (G := G) s i)) r := by
  let T := fun s ↦ LinearMap.toContinuousLinearMap (bvpMap (G := G) s i)
  let A : (V → ℝ) →ₗ[ℝ] ((V → ℝ) →L[ℝ] (V → ℝ)) :=
    { toFun := fun s ↦ T s - T 0
      map_add' := by
        intro s t
        ext x k
        by_cases hk : k = i <;> simp [T, bvpMap, hk, gen, add_mul, sum_add_distrib]
      map_smul' := by
        intro a s
        ext x k
        by_cases hk : k = i <;> simp [T, bvpMap, hk, gen, mul_assoc, mul_sum] }
  have hA : ContDiffAt ℝ 1 (fun s ↦ T s - T 0) r :=
    (LinearMap.toContinuousLinearMap A).contDiff.contDiffAt
  simpa only [sub_add_cancel] using hA.add (contDiffAt_const (c := T 0))

/-- Continuous differentiability in all the rates at each strictly positive vector. -/
theorem contDiffAt_hitAt (hconn : G.Connected) {r : V → ℝ} (hr : ∀ v, 0 < r v)
    (i : V) : ContDiffAt ℝ 1 (fun s : V → ℝ ↦ hitAt G s i) r := by
  have h : ContDiffAt ℝ 1 Ring.inverse
      (LinearMap.toContinuousLinearMap (bvpMap (G := G) r i)) := by
    obtain ⟨u, hu⟩ := isUnit_bvpMap hconn hr i
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  exact (h.comp r (contDiffAt_bvpMap (G := G) r i)).clm_apply
    (contDiffAt_const (c := fun k ↦ if k = i then (0 : ℝ) else 1))

theorem differentiableAt_hitAt (hconn : G.Connected) {r : V → ℝ} (hr : ∀ v, 0 < r v)
    (i : V) : DifferentiableAt ℝ (fun s : V → ℝ ↦ hitAt G s i) r :=
  (contDiffAt_hitAt hconn hr i).differentiableAt one_ne_zero

end NonlinearVRJP.Poisson
