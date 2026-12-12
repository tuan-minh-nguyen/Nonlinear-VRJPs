/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Ring

/-!
# Integration by parts for Lemma 6.1

In the estimate of `paper/main.tex`, lines 2205–2208, we first control the
integral of each centred indicator. Here we bound the integral after multiplication
by a Lipschitz function of time.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace NonlinearVRJP

/-- Suppose that `B` bounds the absolute value of the integral of `g` over
every interval `[0,t]` in `[0,T]`. For a function `f` bounded in absolute value by
`C` with Lipschitz constant `D`, we bound the integral of `f * g` on the same intervals. -/
theorem abs_integral_mul_le_of_primitive {f g : ℝ → ℝ} {B C T : ℝ} {D : ℝ≥0}
    (hf : LipschitzOnWith D f (Icc 0 T)) (hC : ∀ u ∈ Icc 0 T, |f u| ≤ C)
    (hg : IntervalIntegrable g volume 0 T) (hB : 0 ≤ B)
    (hG : ∀ u ∈ Icc 0 T, |∫ s in (0 : ℝ)..u, g s| ≤ B)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |∫ s in (0 : ℝ)..t, f s * g s| ≤ (C + D * T) * B := by
  let G := fun u ↦ ∫ s in (0 : ℝ)..u, g s
  have hh : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  have ha := (hf.mono hh).absolutelyContinuousOnInterval
  have hi := hg.mono_set (hh.trans Icc_subset_uIcc)
  have hG' : AbsolutelyContinuousOnInterval G 0 t :=
    hi.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have heq : (∫ s in (0 : ℝ)..t, f s * g s) =
      ∫ s in (0 : ℝ)..t, f s * deriv G s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hi.ae_hasDerivAt_integral] with s hs hs'
    exact congrArg (f s * ·) (hs (uIoc_subset_uIcc hs') 0 (by simp)).deriv.symm
  have hrem : ‖∫ s in (0 : ℝ)..t, deriv f s * G s‖ ≤ D * B * |t - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
    have hne : ∀ᵐ s ∂volume, s ≠ t := by simp [ae_iff]
    filter_upwards [hne] with s hs hs'
    rw [uIoc_of_le ht.1] at hs'
    have hsT := (lt_of_le_of_ne hs'.2 hs).trans_le ht.2
    rw [norm_mul]
    exact mul_le_mul (norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hs'.1 hsT) hf)
      (by rw [Real.norm_eq_abs]; exact hG s ⟨hs'.1.le, hsT.le⟩) (norm_nonneg _) D.coe_nonneg
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hrem
  have h₀ : G 0 = 0 := by simp [G]
  rw [heq, ha.integral_mul_deriv_eq_deriv_mul hG', h₀, mul_zero, sub_zero]
  calc
    _ ≤ |f t * G t| + |∫ s in (0 : ℝ)..t, deriv f s * G s| := abs_sub _ _
    _ ≤ C * B + D * B * T := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul (hC t ht) (hG t ht) (abs_nonneg _)
        ((abs_nonneg _).trans (hC t ht)))
        (hrem.trans (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg D.coe_nonneg hB)))
    _ = _ := by ring

end NonlinearVRJP
