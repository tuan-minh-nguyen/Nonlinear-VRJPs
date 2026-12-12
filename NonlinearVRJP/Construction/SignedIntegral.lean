/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.NextJump
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Signed compensation on one holding interval

In Proposition 5.1(a) (`paper/main.tex`, lines 882–888), the increment
at a jump can have either sign. We pass from the nonnegative integral
identity to a signed identity. We check integrability of the time
integral by applying the same identity to the absolute value.
-/

public section

open SimpleGraph Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace NonlinearVRJP

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A bounded jump J and its compensating density F. We test against
positively homogeneous functions to include both signs and the norm. -/
theorem integral_sub_eq_zero_of_compensation {J : Ω → ℝ} {F : Ω × ℝ → ℝ}
    (hJ : Integrable J P) (hF : AEMeasurable F (P.prod volume))
    (he : ∀ p : ℝ → ℝ, Measurable p → p 0 = 0 →
      (∀ a b, 0 ≤ b → p (a*b) = p a * b) →
      (∫⁻ ω, ENNReal.ofReal (p (J ω)) ∂P) =
        ∫⁻ ω, ∫⁻ u : ℝ, ENNReal.ofReal (p (F (ω,u))) ∂volume ∂P) :
    let D := fun ω ↦ J ω - ∫ u : ℝ, F (ω,u)
    Integrable D P ∧ (∫ ω, D ω ∂P) = 0 := by
  have eq (p : ℝ → ℝ) (hp : Measurable p) (hz : p 0 = 0)
      (hm : ∀ a b, 0 ≤ b → p (a*b) = p a * b) :
      (∫⁻ ω, ENNReal.ofReal (p (J ω)) ∂P) =
      ∫⁻ z, ENNReal.ofReal (p (F z)) ∂P.prod volume :=
    (he p hp hz hm).trans (lintegral_prod _
      (hp.comp_aemeasurable hF).ennreal_ofReal).symm
  have hi : Integrable F (P.prod volume) := by
    refine ⟨hF.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    rw [← eq (fun x ↦ ‖x‖) measurable_id.norm (norm_zero) (fun a b hb ↦ by
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hb])]
    exact (hasFiniteIntegral_iff_norm _).mp hJ.hasFiniteIntegral
  refine ⟨hJ.sub hi.integral_prod_left, ?_⟩
  rw [integral_sub hJ hi.integral_prod_left, ← integral_prod F hi, sub_eq_zero,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hJ,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
  have hp := eq id measurable_id rfl (fun _ _ _ ↦ rfl)
  have hn := eq (fun x ↦ -x) measurable_id.neg neg_zero (fun a b _ ↦ (neg_mul a b).symm)
  simp only [id_eq] at hp
  rw [hp, hn]

end NonlinearVRJP
