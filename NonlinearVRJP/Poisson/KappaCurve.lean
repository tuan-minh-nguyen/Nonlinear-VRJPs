/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.HitDifferentiable
public import NonlinearVRJP.Poisson.PotentialBounds
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Varying the local time at one vertex

For the partial derivatives in Proposition 5.1 and Lemmas 5.4 and 5.6
(`paper/main.tex`, lines 877–893, 1001–1003 and 1301–1303), we keep all
rates except the one at `k` fixed. We write `x` for the local time there,
so the rate changes from `r k = w x` to `w t`.
-/

@[expose] public section
noncomputable section

namespace NonlinearVRJP.Poisson

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The function κ of the local time at `k` with the remaining rates fixed. -/
def kappaCurve (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℝ) (w : ℝ → ℝ)
    (i j k h : V) (t : ℝ) : ℝ :=
  let s := Function.update r k (w t)
  (hitAt G s i k - hitAt G s i h) - (hitAt G s j k - hitAt G s j h)

variable {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
  {r : V → ℝ} (hr : ∀ v, 0 < r v) {w : ℝ → ℝ} {x c : ℝ}

theorem kappaCurve_eq_kappa (i j k h : V) (he : w x = r k) :
    kappaCurve G r w i j k h x = kappa hconn hr i j k h := by
  simp only [kappaCurve, he, Function.update_eq_self, hitAt_eq_hit hconn hr, kappa]

omit [Fintype V] in
theorem updated_rate_pos (hr : ∀ v, 0 < r v) (k : V) {z : ℝ} (hz : 0 < z) (v : V) :
    0 < Function.update r k z v := by
  by_cases hv : v = k
  · simpa [hv] using hz
  · simpa [Function.update_of_ne hv] using hr v

omit [Fintype V] in
theorem differentiableWithinAt_rate_update (r : V → ℝ) (k : V)
    (hd : DifferentiableWithinAt ℝ w (Set.Ici c) x) :
    DifferentiableWithinAt ℝ (fun t ↦ Function.update r k (w t)) (Set.Ici c) x := by
  refine differentiableWithinAt_pi.mpr fun v ↦ ?_
  by_cases hv : v = k
  · simpa [hv] using hd
  · simpa only [Function.update_of_ne hv] using
      (differentiableWithinAt_const (𝕜 := ℝ) (x := x) (s := Set.Ici c) (r v))

include hconn hr in
theorem differentiableWithinAt_kappaCurve (i j k h : V) (he : w x = r k)
    (hd : DifferentiableWithinAt ℝ w (Set.Ici c) x) :
    DifferentiableWithinAt ℝ (kappaCurve G r w i j k h) (Set.Ici c) x := by
  let R := fun t ↦ Function.update r k (w t)
  have hR : R x = r := by simp [R, he]
  have d (a b : V) : DifferentiableWithinAt ℝ (fun t ↦ hitAt G (R t) a b) (Set.Ici c) x := by
    have ha : DifferentiableAt ℝ (fun s ↦ hitAt G s a) (R x) := by
      rw [hR]
      exact differentiableAt_hitAt hconn hr a
    exact differentiableWithinAt_pi.mp
      (ha.comp_differentiableWithinAt x (differentiableWithinAt_rate_update r k hd)) b
  exact ((d i k).sub (d i h)).sub ((d j k).sub (d j h))

end NonlinearVRJP.Poisson
