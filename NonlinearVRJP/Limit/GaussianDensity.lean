/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Limit.GaussianLinear
public import NonlinearVRJP.Limit.ProductDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Density of a nonsingular centred Gaussian vector

To verify the density in Corollary 1.4 (`paper/main.tex`, lines 170–173),
we change variables from a vector of independent standard normal variables.
We leave the positive normalising constant unspecified as in line 171.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

open Matrix

/-- We express the density with respect to product Lebesgue measure in
terms of the inverse of the covariance matrix. -/
theorem gaussian_density_of_covariance {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ι → ℝ} {C : Matrix ι ι ℝ}
    (hX : HasGaussianLaw X P) (hx : ∀ i, (∫ ω, X ω i ∂P) = 0)
    (hc : ∀ i j, (∫ ω, X ω i * X ω j ∂P) = C i j) (hd : IsUnit C.det) :
    ∃ c > (0 : ℝ), P.map X = volume.withDensity
      (fun z ↦ ENNReal.ofReal (c * Real.exp (-(z ⬝ᵥ (C⁻¹ *ᵥ z)) / 2))) := by
  obtain ⟨e, he, hq⟩ := exists_gaussian_linear_equiv hX hx hc hd
  obtain ⟨b, hb, hp⟩ := gaussian_product_density ι
  let d := |(LinearMap.det e.toLinearMap)⁻¹|
  have hdet : LinearMap.det e.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact e.det.isUnit.ne_zero
  have hd' : 0 < d := abs_pos.mpr (inv_ne_zero hdet)
  have hvol : (volume : Measure (ι → ℝ)).map e = ENNReal.ofReal d • volume :=
    Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet
  let f := fun z : ι → ℝ ↦ ENNReal.ofReal (b * Real.exp (-(∑ i, (z i) ^ 2) / 2))
  have hm : Measurable e := e.toContinuousLinearEquiv.continuous.measurable
  have hi : Measurable e.symm := e.toContinuousLinearEquiv.symm.continuous.measurable
  have hf : Measurable f := by unfold f; fun_prop
  have hmap : (volume.withDensity f).map e = (volume.map e).withDensity (f ∘ e.symm) := by
    ext s hs
    rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs,
      setLIntegral_map hs (hf.comp hi) hm]
    simp only [Function.comp_apply, LinearEquiv.symm_apply_apply]
  refine ⟨d * b, mul_pos hd' hb, ?_⟩
  rw [he, hp, hmap, hvol, withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext z
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, f, hq, mul_assoc,
    ENNReal.ofReal_mul hd'.le]

end NonlinearVRJP
