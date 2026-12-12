/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Existence of the Gaussian law for a finite collection of times

For Theorem 1.3 (`paper/main.tex`, lines 2286–2292), we first check that the
symmetric matrix in the limiting characteristic function is positive
semidefinite. We then construct the centred Gaussian law with this covariance.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Matrix

namespace NonlinearVRJP

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ι → ℝ} {R : ι → ι → ℝ}

/-- We recover a centred Gaussian law from the limits of the characteristic functions
of all linear combinations. No strict positivity of the covariance matrix is needed. -/
theorem exists_gaussian_of_tendsto_charFun
    (hX : ∀ n, AEMeasurable (X n) P) (hsymm : ∀ i j, R i j = R j i)
    (h : ∀ w : ι → ℝ, Tendsto (fun n ↦ ∫ ω,
        Complex.exp (↑(∑ i, w i * X n ω i) * Complex.I) ∂P) atTop
      (𝓝 (Complex.exp (-(↑(∑ i, ∑ j, (w i * w j) * R i j) : ℂ) / 2)))) :
    ∃ Q : Measure (ι → ℝ), IsProbabilityMeasure Q ∧ HasGaussianLaw (fun z ↦ z) Q ∧
      (∀ i, (∫ z, z i ∂Q) = 0) ∧ (∀ i j, (∫ z, z i * z j ∂Q) = R i j) := by
  classical
  have hR : (Matrix.of R).PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg (.ext fun i j ↦ ?_) fun w ↦ ?_
    · simpa only [of_apply, star_trivial] using hsymm j i
    have hb (n : ℕ) : ‖∫ ω,
        Complex.exp (↑(∑ i, w i * X n ω i) * Complex.I) ∂P‖ ≤ 1 := by
      let f := fun ω ↦ ∑ i, w i * X n ω i
      have hf : AEMeasurable f P :=
        (show Measurable (fun x : ι → ℝ ↦ ∑ i, w i * x i) by fun_prop).comp_aemeasurable (hX n)
      have := (Measure.isProbabilityMeasure_map_iff hf).mpr inferInstance
      have hn := norm_charFun_le_one (μ := P.map f) (1 : ℝ)
      rw [charFun_apply_real, integral_map hf (by fun_prop)] at hn
      simpa only [Complex.ofReal_one, one_mul] using hn
    have hq := le_of_tendsto' (h w).norm hb
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.div_ofNat_re, Complex.neg_re,
      Complex.ofReal_re, div_le_iff₀ zero_lt_two, zero_mul, neg_nonpos] at hq
    simpa only [star_trivial, dotProduct, mulVec, of_apply, Finset.mul_sum,
      mul_assoc, mul_comm, mul_left_comm] using hq
  let μ := multivariateGaussian 0 (Matrix.of R)
  let e := EuclideanSpace.equiv ι ℝ
  have hz (i : ι) : (∫ x, x i ∂multivariateGaussian 0 (Matrix.of R)) = 0 := by
    rw [← EuclideanSpace.coe_proj, ContinuousLinearMap.integral_comp_id_comm
      IsGaussian.integrable_id, integral_id_multivariateGaussian, map_zero]
  refine ⟨μ.map e, inferInstance, IsGaussian.hasGaussianLaw_id, fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [integral_map e.continuous.aemeasurable (continuous_apply i).aestronglyMeasurable]
    exact hz i
  · rw [integral_map e.continuous.aemeasurable (by fun_prop)]
    have hc := covariance_eval_multivariateGaussian (μ := 0) hR i j
    simp only [covariance, hz, sub_zero] at hc
    exact hc

end NonlinearVRJP
