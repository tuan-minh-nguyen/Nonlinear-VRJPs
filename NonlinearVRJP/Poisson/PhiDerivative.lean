/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.KappaCurve
public import NonlinearVRJP.Poisson.Phi
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp

/-!
# The derivative of φ with respect to one local time

For Proposition 5.1(b) (paper/main.tex, lines 889–892 and 923–934),
we vary the local time at k, keeping the other rates fixed. We differentiate
the finite sum in the formula for φ and obtain the integrand in the
finite variation term. At the lower endpoint c we take the right derivative.
-/

@[expose] public section

noncomputable section

open Finset

namespace NonlinearVRJP.Poisson

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The function φ of the local time at k. In the sum over the other vertices,
only κ depends on this local time. -/
def phiCurve (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℝ) (w : ℝ → ℝ)
    (i j k : V) (t : ℝ) : ℝ :=
  -(∑ h ∈ univ.erase k, r h * kappaCurve G r w i j k h t) /
    (∑ v, Function.update r k (w t) v) ^ 2

variable {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
  {r : V → ℝ} (hr : ∀ v, 0 < r v) {w : ℝ → ℝ} {x c w' : ℝ}

local notation "W" => ∑ v, r v
local notation "κ" => kappa hconn hr

/-- At the given local time we recover φ at the original rates. -/
theorem phiCurve_eq_phi (i j k : V) (he : w x = r k) :
    phiCurve G r w i j k x = phi hconn hr i j k := by
  simp only [phiCurve, he, Function.update_eq_self, kappaCurve_eq_kappa hconn hr i j k _ he,
    phi_eq_neg_sum_kappa]

/-- At every local time with positive weight we recover φ at the updated rates. -/
theorem phiCurve_eq_phi_update (i j k : V) (hw : 0 < w x) :
    phiCurve G r w i j k x = phi hconn (updated_rate_pos hr k hw) i j k := by
  rw [← phiCurve_eq_phi hconn (updated_rate_pos hr k hw) i j k
    (w := w) (x := x) (Function.update_self k (w x) r).symm]
  simp only [phiCurve, kappaCurve, Function.update_idem]
  congr 2
  exact sum_congr rfl fun h hh ↦ by rw [Function.update_of_ne (ne_of_mem_erase hh)]

/-- The two terms in the derivative of φ in paper/main.tex, lines 930–934. -/
theorem hasDerivWithinAt_phiCurve (i j k : V) (he : w x = r k)
    (hd : HasDerivWithinAt w w' (Set.Ici c) x) :
    HasDerivWithinAt (phiCurve G r w i j k)
      (2 * w' / W ^ 3 * (∑ h ∈ univ.erase k, r h * κ i j k h) -
       1 / W ^ 2 * ∑ h ∈ univ.erase k, r h *
         derivWithin (kappaCurve G r w i j k h) (Set.Ici c) x) (Set.Ici c) x := by
  have := hconn.nonempty
  have hp : 0 < W := sum_pos (fun v _ ↦ hr v) univ_nonempty
  let R := fun t ↦ ∑ v, Function.update r k (w t) v
  have hR : R x = W := by simp [R, he]
  have dR : HasDerivWithinAt R w' (Set.Ici c) x := by
    unfold R
    simp_rw [sum_update_of_mem (mem_univ k)]
    exact hd.add_const _
  have dN := HasDerivWithinAt.fun_sum (u := univ.erase k)
    (A := fun h t ↦ r h * kappaCurve G r w i j k h t)
    (fun h _ ↦ HasDerivWithinAt.const_mul (r h) (differentiableWithinAt_kappaCurve hconn hr i j k h he
      hd.differentiableWithinAt).hasDerivWithinAt)
  refine (dN.neg.fun_div (dR.fun_pow 2) (pow_ne_zero _ (hR.symm ▸ hp.ne'))).congr_deriv ?_
  simp only [Pi.neg_apply, kappaCurve_eq_kappa hconn hr i j k _ he, hR]
  norm_num
  field_simp
  ring

/-- We include the zero term at k to write the derivative as the sum in
Proposition 5.1(b), line 891. -/
theorem derivWithin_phiCurve (i j k : V) (hx : c ≤ x) (he : w x = r k)
    (hd : HasDerivWithinAt w w' (Set.Ici c) x) :
    derivWithin (phiCurve G r w i j k) (Set.Ici c) x =
      ∑ h, r h / W ^ 2 * (2 * w' / W * κ i j k h -
        derivWithin (kappaCurve G r w i j k h) (Set.Ici c) x) := by
  rw [(hasDerivWithinAt_phiCurve hconn hr i j k he hd).derivWithin
    (uniqueDiffOn_Ici c x hx)]
  have hz : κ i j k k = 0 := by simp [kappa]
  have h0 : kappaCurve G r w i j k k = Function.const ℝ 0 := by
    funext t
    simp [kappaCurve]
  conv_rhs => rw [← add_sum_erase _ _ (mem_univ k)]
  rw [mul_sum, mul_sum, ← sum_sub_distrib,
    hz, h0, derivWithin_const, Pi.zero_apply, mul_zero, sub_zero, mul_zero, zero_add]
  exact sum_congr rfl fun h _ ↦ by ring

end NonlinearVRJP.Poisson
