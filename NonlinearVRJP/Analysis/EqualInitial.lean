/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Provider.OdeUniqueness
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Equal initial local times

Source: `paper/main.tex`, lines 174–179 and 2310–2321.

We solve the ODE for equal initial local times and evaluate the scalar integral
in the covariance formula. We write `N` for the number of vertices in the integrals.
-/

public section

noncomputable section

open Set

namespace NonlinearVRJP

variable {V : Type*} [Fintype V] [Nonempty V] {θ α t N : ℝ}

/-- With equal initial values the solution of (gff:ode) is affine. -/
theorem ode_eq_of_eq_const (hθ : 0 < θ) (hα : 1 < α)
    {y : ℝ → V → ℝ} (hy₀ : y 0 = fun _ ↦ θ)
    (hy : ∀ s, 0 ≤ s → HasDerivWithinAt y
      (fun v ↦ y s v ^ α / ∑ u, y s u ^ α) (Ici 0) s)
    (ht : 0 ≤ t) (v : V) : y t v = θ + t / Fintype.card V := by
  let z : ℝ → V → ℝ := fun s _ ↦ θ + s / Fintype.card V
  have hN : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hz : Provider.IsOdeSolution (fun _ ↦ θ) α z := by
    refine ⟨by ext; simp [z], fun s hs ↦ hasDerivWithinAt_pi.mpr fun i ↦ ?_⟩
    have hp := Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg hθ (div_nonneg hs hN.le)) α
    have he : z s i ^ α / (∑ u, z s u ^ α) = 1 / Fintype.card V := by
      simp only [z, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    rw [he]
    exact ((hasDerivWithinAt_id s (Ici 0)).div_const (Fintype.card V : ℝ)).const_add θ
  exact congrFun (Provider.ode_solution_unique (fun _ ↦ θ) (fun _ ↦ hθ) α hα
    y z ⟨hy₀, hy⟩ hz ht) v

/-- The variance factor in (gff:sigma), obtained by integrating the covariance
density in line 2318. -/
theorem integral_eq_variance_factor (hθ : 0 < θ) (hα : 1 < α) (hN : 0 < N)
    (ht : 0 ≤ t) :
    2 / N * (∫ s in (0 : ℝ)..t, (θ + s / N) ^ (-3 * α)) =
      2 / (3 * α - 1) * (θ ^ (1 - 3 * α) - (θ + t / N) ^ (1 - 3 * α)) := by
  have hz : (0 : ℝ) ∉ uIcc θ (θ + t / N) := by
    rw [uIcc_of_le (le_add_of_nonneg_right (div_nonneg ht hN.le))]
    exact fun h ↦ hθ.not_ge h.1
  rw [intervalIntegral.integral_comp_add_div (fun s : ℝ ↦ s ^ (-3 * α)) hN.ne' θ,
    zero_div, add_zero, smul_eq_mul, integral_rpow (Or.inr ⟨by linarith, hz⟩)]
  rw [show -3 * α + 1 = 1 - 3 * α by ring]
  have hne : 0 < 3 * α - 1 := by linarith
  rw [show 1 - 3 * α = -(3 * α - 1) by ring]
  field_simp
  ring

/-- The variance factor in (gff:sigma) is nonnegative, including at time zero. -/
theorem variance_factor_nonneg (hθ : 0 < θ) (hα : 1 < α) (hN : 0 < N)
    (ht : 0 ≤ t) :
    0 ≤ 2 / (3 * α - 1) * (θ ^ (1 - 3 * α) - (θ + t / N) ^ (1 - 3 * α)) := by
  rw [← integral_eq_variance_factor hθ hα hN ht]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht fun s hs ↦ ?_)
  exact Real.rpow_nonneg (add_nonneg hθ.le (div_nonneg hs.1 hN.le)) _

/-- After scaling the resistances as in line 2316, the covariance at times `s,t`
is the variance factor at `min s t` times the pinned covariance `R / 2` of line 173.
Here `R` is the sum of the two resistances to the root minus the mutual resistance. -/
theorem integral_rescaled_covariance (hθ : 0 < θ) (hα : 1 < α) (hN : 0 < N)
    {s : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (R : ℝ) :
    (∫ u in (0 : ℝ)..min s t, (θ + u / N) ^ (-2 * α) * R / (N * (θ + u / N) ^ α)) =
      2 / (3 * α - 1) * (θ ^ (1 - 3 * α) - (θ + min s t / N) ^ (1 - 3 * α)) *
        (R / 2) := by
  have hst := le_min hs ht
  rw [← integral_eq_variance_factor hθ hα hN hst]
  calc
    _ = ∫ u in (0 : ℝ)..min s t, (R / N) * (θ + u / N) ^ (-3 * α) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hst] at hu
      have hpos := add_pos_of_pos_of_nonneg hθ (div_nonneg hu.1 hN.le)
      rw [show -3 * α = -2 * α - α by ring, Real.rpow_sub hpos]
      ring
    _ = _ := by rw [intervalIntegral.integral_const_mul]; ring

end NonlinearVRJP
