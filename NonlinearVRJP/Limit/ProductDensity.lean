/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Joint density of independent standard Gaussian variables

For the pinned field in Corollary 1.4 (`paper/main.tex`, lines 170–179),
we first compute the density of a finite family of independent standard
Gaussian variables with respect to product Lebesgue measure.
-/

public section

open MeasureTheory ProbabilityTheory Filter

namespace NonlinearVRJP

/-- We identify the joint density by integrating over measurable rectangles. -/
theorem gaussian_product_density (ι : Type*) [Fintype ι] :
    ∃ c : ℝ, 0 < c ∧ Measure.pi (fun _ : ι ↦ gaussianReal 0 1) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (c * Real.exp (-(∑ i, (z i) ^ 2) / 2))) := by
  let c := (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι
  have he (z : ι → ℝ) : c * Real.exp (-(∑ i, (z i) ^ 2) / 2) =
      ∏ i, gaussianPDFReal 0 1 (z i) := by
    simp only [c, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
  refine ⟨c, by unfold c; positivity, Measure.pi_eq fun s hs ↦ ?_⟩
  let μ := fun i ↦ (volume : Measure ℝ).restrict (s i)
  have hi : Integrable (fun z : ι → ℝ ↦ ∏ i, gaussianPDFReal 0 1 (z i)) (Measure.pi μ) :=
    Integrable.fintype_prod (f := fun _ ↦ gaussianPDFReal 0 1)
      (fun _ ↦ (integrable_gaussianPDFReal _ _).restrict)
  have hp (z : ι → ℝ) : 0 ≤ ∏ i, gaussianPDFReal 0 1 (z i) :=
    Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  simp_rw [he, gaussianReal_apply_eq_integral 0 one_ne_zero]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hp),
    integral_fintype_prod_eq_prod (fun _ : ι ↦ gaussianPDFReal 0 1)]
  exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦ integral_nonneg (gaussianPDFReal_nonneg _ _)

end NonlinearVRJP
