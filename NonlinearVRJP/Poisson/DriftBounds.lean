/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.PhiSmooth
public import NonlinearVRJP.Poisson.KappaDerivative
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp

/-!
# Bounds on the integrand of the finite variation term

For Propositions 5.5 and 5.7 (paper/main.tex, lines 1180–1213 and 1511–1530),
we estimate the derivative of φ at the current vertex k. We first bound the
terms in the sum of line 891 by the invariant probabilities times a common
bound. We then compare the potential at the two endpoints.
-/

public section

open Finset Set

namespace NonlinearVRJP.Poisson

private lemma abs_drift_term_le {a R W d A K D : ℝ} (ha : 0 < a)
    (hR : 0 < R) (hle : R ≤ W) (hd : 0 ≤ d) (hA : 0 ≤ A)
    (hK : |K| ≤ W * A) (hD : |D| ≤ 2 * d * W / R * A) :
    |a / W ^ 2 * (2 * d / W * K - D)| ≤ a / W * (4 * d / R * A) := by
  have hW := hR.trans_le hle
  have h : |2 * d / W * K| ≤ 2 * d * W / R * A := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * d / W by positivity)]
    refine (mul_le_mul_of_nonneg_left hK (by positivity)).trans ?_
    rw [← mul_assoc, div_mul_cancel₀ _ hW.ne']
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hR).mpr
      (mul_le_mul_of_nonneg_left hle (by positivity))) hA
  rw [abs_mul, abs_of_nonneg (show 0 ≤ a / W ^ 2 by positivity)]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h hD))
    (by positivity)).trans_eq ?_
  field_simp
  ring

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (hconn : G.Connected) {w : ℝ → ℝ} {c : ℝ}
  (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c))
  (hC : ContDiffOn ℝ 1 w (Ici c)) {i j : V} {z : V → ℝ}

include hconn hw hm hC

/-- The pointwise bound on the derivative of φ in terms of the difference
between the maximal and minimal values of the potential. -/
theorem abs_phiPartial_le (i j k : V) (hz : ∀ v, c ≤ z v) :
    |phiPartial G c w i j k z| ≤ 4 * derivWithin w (Ici c) (z k) / w (z k) *
      (potential hconn (fun v ↦ hw (z v) (hz v)) i j i -
        potential hconn (fun v ↦ hw (z v) (hz v)) i j j) := by
  have := hconn.nonempty
  let r := fun v ↦ w (z v)
  have hr (v) : 0 < r v := hw _ (hz v)
  let u := potential hconn hr i j
  have hA : 0 ≤ u i - u j := sub_nonneg.mpr (potential_le_left hconn hr i j j)
  have hle : r k ≤ ∑ v, r v := single_le_sum (f := r) (fun v _ ↦ (hr v).le) (mem_univ k)
  have hd := hC.differentiableOn one_ne_zero (z k) (hz k)
  have he : w (z k) = r k := rfl
  rw [phiPartial_eq_sum hconn hw hC i j k hz]
  let B := 4 * derivWithin w (Ici c) (z k) / r k * (u i - u j)
  have hmean : ∑ h, invariant r h * B = B := by
    rw [← sum_mul, sum_invariant r hr, one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans_eq hmean)
  intro h _
  refine abs_drift_term_le (hr h) (hr k) hle hm.derivWithin_nonneg hA ?_
    (abs_derivWithin_kappaCurve_le hconn hr hw hm (hz k) hd i j k h he)
  rw [kappaCurve_eq_kappa hconn hr i j k h he, abs_kappa_eq_sum_mul_abs_sub_potential]
  exact mul_le_mul_of_nonneg_left (abs_sub_potential_le hconn hr i j k h)
    ((hr k).le.trans hle)

/-- For adjacent endpoints we divide by the product of their rates. -/
theorem abs_phiPartial_le_of_adj (hij : G.Adj i j) (k : V) (hz : ∀ v, c ≤ z v) :
    |phiPartial G c w i j k z| ≤ 4 * derivWithin w (Ici c) (z k) /
      (w (z k) * w (z i) * w (z j)) := by
  have hd : 0 ≤ derivWithin w (Ici c) (z k) := hm.derivWithin_nonneg
  refine (abs_phiPartial_le hconn hw hm hC i j k hz).trans
    ((mul_le_mul_of_nonneg_left
      (potential_sub_le_of_adj hconn (fun v ↦ hw (z v) (hz v)) hij)
      (div_nonneg (by positivity) (hw _ (hz k)).le)).trans_eq ?_)
  rw [div_mul_div_comm, mul_one, mul_assoc (w (z k))]

/-- At distance two we divide by the smaller endpoint rate. In this bound
we take b to be any common positive lower bound for the rates. -/
theorem abs_phiPartial_le_of_dist_eq_two (hij : G.dist i j = 2)
    {b : ℝ} (hb : 0 < b) (hl : ∀ v, b ≤ w (z v)) (k : V) (hz : ∀ v, c ≤ z v) :
    |phiPartial G c w i j k z| ≤ (8 / b) * (derivWithin w (Ici c) (z k) / w (z k)) /
      min (w (z i)) (w (z j)) := by
  have hd : 0 ≤ derivWithin w (Ici c) (z k) := hm.derivWithin_nonneg
  refine (abs_phiPartial_le hconn hw hm hC i j k hz).trans
    ((mul_le_mul_of_nonneg_left
      (potential_sub_le_of_dist_eq_two hconn (fun v ↦ hw (z v) (hz v)) hij hb hl)
      (div_nonneg (by positivity) (hw _ (hz k)).le)).trans_eq ?_)
  rw [div_mul_div_comm, div_mul_div_comm, div_div]
  congr 1 <;> ring

end NonlinearVRJP.Poisson
