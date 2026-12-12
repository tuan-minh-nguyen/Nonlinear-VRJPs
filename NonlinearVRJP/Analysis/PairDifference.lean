/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.Decomposition
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

/-!
# Differences of the martingales at two vertices

For the quadratic covariations in `paper/main.tex`, lines 2260–2268,
we identify the difference of two martingales with the compensated
process for the corresponding pair of vertices. We apply the
decomposition of Proposition 5.2 (lines 944–959) to the three pairs.
-/

public section

open Set Filter MeasureTheory

namespace NonlinearVRJP

open Poisson

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {c : ℝ} {w : ℝ → ℝ} (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t)
  {ℓ : V → ℝ} {χ : G.Dart → ℕ → ℝ} (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e n, 0 ≤ χ e n)
  (hC : ContDiffOn ℝ 1 w (Ici c))

/-- The common column for the reference vertex cancels. -/
theorem phiAt_sub_phiAt (r : V → ℝ) (i j a k : V) :
    phiAt G r i a k - phiAt G r j a k = phiAt G r i j k := by
  unfold phiAt
  exact sub_sub_sub_cancel_right _ _ _

include hconn hw hC

/-- The same identity holds for the derivative at the current vertex,
including the right derivative at the lower endpoint. -/
theorem phiPartial_sub_phiPartial (i j a k : V) {z : V → ℝ} (hz : ∀ v, c ≤ z v) :
    phiPartial G c w i a k z - phiPartial G c w j a k z = phiPartial G c w i j k z := by
  let r := fun v ↦ w (z v)
  have hr (v) : 0 < r v := hw _ (hz v)
  have hd := differentiableWithinAt_rate_update r k
    (hC.differentiableOn one_ne_zero (z k) (hz k))
  have h (b : V) : DifferentiableWithinAt ℝ
      (fun t ↦ phiAt G (Function.update r k (w t)) b a k) (Ici c) (z k) := by
    have hφ : DifferentiableAt ℝ (fun s ↦ phiAt G s b a k) (Function.update r k (w (z k))) :=
      (contDiffAt_phiAt hconn (updated_rate_pos hr k (hw _ (hz k))) b a k).differentiableAt
        one_ne_zero
    exact hφ.comp_differentiableWithinAt (z k) hd
  unfold phiPartial
  rw [← derivWithin_fun_sub (h i) (h j)]
  simp only [phiAt_sub_phiAt, r]

variable [G.LocallyFinite] {hG : ∀ v, (G.neighborSet v).Nonempty}
  {ρ : V}
  (htend : Tendsto (fun n ↦ (skeleton hG w ℓ ρ χ n).time) atTop atTop)

include hc hχ htend

/-- Pathwise difference of the finite variation processes at time t. -/
theorem phiDrift_sub_phiDrift (i j a : V) {t : ℝ} (ht : 0 ≤ t) :
    phiDrift hG c w ℓ ρ χ i a t - phiDrift hG c w ℓ ρ χ j a t =
      phiDrift hG c w ℓ ρ χ i j t := by
  have hi := intervalIntegrable_phiPartial hconn hw hc hχ hC htend
  unfold phiDrift
  rw [← intervalIntegral.integral_sub (hi i a ht) (hi j a ht)]
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le ht]
  exact fun u hu ↦ phiPartial_sub_phiPartial hconn hw hC i j a _
    (fun v ↦ (hc v).trans (localTime_mem_Icc hw hc hχ v hu.1).1)

/-- Taking differences of the two martingales pinned at ρ, we recover
the compensated process for i and j at each nonnegative time. -/
theorem compensatedPhi_sub_compensatedPhi (i j : V) {t : ℝ} (ht : 0 ≤ t) :
    compensatedPhi hG c w ℓ ρ χ i ρ t - compensatedPhi hG c w ℓ ρ χ j ρ t =
      compensatedPhi hG c w ℓ ρ χ i j t := by
  have h := reciprocalTime_sub_eq hconn hw hc hχ hC htend
  have hd := phiDrift_sub_phiDrift hconn hw hc hχ hC htend i j ρ ht
  have hφ := phiAt_sub_phiAt (G := G) (fun v ↦ w (localTime hG w ℓ ρ χ v t)) i j ρ
    (position hG w ℓ ρ χ t)
  have h₀ := phiAt_sub_phiAt (G := G) (fun v ↦ w (ℓ v)) i j ρ ρ
  linarith only [h i ρ ht, h j ρ ht, h i j ht, hd, hφ, h₀]

end NonlinearVRJP
