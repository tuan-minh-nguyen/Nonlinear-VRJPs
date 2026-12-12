/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.GaussianLaw
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Linear change of variables for a centred Gaussian vector

For the density in Corollary 1.4 (`paper/main.tex`, lines 170–173), we
work on the vertices other than the pinned vertex. Using the positive
square root of the covariance matrix, we express the joint law as the
image of a product of standard Gaussian measures. We also identify the
quadratic form in the exponent after the change of variables.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace NonlinearVRJP

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
  {P : Measure Ω} {X : Ω → ι → ℝ} {C : Matrix ι ι ℝ}

private lemma posSemidef_gaussian_covariance (hX : HasGaussianLaw X P)
    (hx : ∀ i, (∫ ω, X ω i ∂P) = 0)
    (hc : ∀ i j, cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] = C i j) :
    C.PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (.ext fun i j ↦ ?_) fun w ↦ ?_
  · rw [star_trivial, ← hc, ← hc, covariance_comm]
  have h := variance_nonneg (fun ω ↦ ∑ i, w i * X ω i) P
  rw [(gaussian_linear_moments hX hx w).2] at h
  simpa only [star_trivial, dotProduct, mulVec, Finset.mul_sum, hc, mul_comm, mul_left_comm,
    mul_assoc] using h

/-- For nonsingular covariance C we choose a linear equivalence e from the
independent standard Gaussian vector to the prescribed Gaussian law. -/
theorem exists_gaussian_linear_equiv [DecidableEq ι] (hX : HasGaussianLaw X P)
    (hx : ∀ i, (∫ ω, X ω i ∂P) = 0)
    (hc : ∀ i j, (∫ ω, X ω i * X ω j ∂P) = C i j) (hd : IsUnit C.det) :
    ∃ e : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ),
      P.map X = (Measure.pi (fun _ : ι ↦ gaussianReal 0 1)).map e ∧
      ∀ z, (∑ i, (e.symm z i) ^ 2) = z ⬝ᵥ (C⁻¹ *ᵥ z) := by
  have hcov (i j : ι) : cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] = C i j := by
    simp only [covariance, hx, sub_zero, hc]
  have hC := posSemidef_gaussian_covariance hX hx hcov
  let L := CFC.sqrt C
  have hL : L * L = C := CFC.sqrt_mul_sqrt_self C hC.nonneg
  have hdet : IsUnit L.det := by
    rwa [← hL, det_mul, isUnit_mul_self_iff] at hd
  let e := L.toLinearEquiv (Pi.basisFun ℝ ι) hdet
  have he (x : ι → ℝ) : e x = L *ᵥ x := by
    rw [show e = L.toLinearEquiv (Pi.basisFun ℝ ι) hdet from rfl, toLinearEquiv_apply,
      toLin_eq_toLin', toLin'_apply]
  refine ⟨e, ?_, ?_⟩
  · let F := EuclideanSpace.equiv ι ℝ
    let μ := multivariateGaussian 0 C
    have hF : HasGaussianLaw (fun x ↦ F x) μ :=
      (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun F.toContinuousLinearMap
    have hz (i : ι) : (∫ x, F x i ∂μ) = 0 := by
      change (∫ x, x i ∂multivariateGaussian 0 C) = 0
      rw [← EuclideanSpace.coe_proj, ContinuousLinearMap.integral_comp_id_comm
        IsGaussian.integrable_id, integral_id_multivariateGaussian, map_zero]
    have hxy := gaussian_map_eq_of_covariance hX hF hx hz (fun i j ↦
      (hcov i j).trans (covariance_eval_multivariateGaussian (μ := 0) hC i j).symm)
    rw [hxy]
    unfold μ multivariateGaussian
    rw [← map_pi_eq_stdGaussian, Measure.map_map F.continuous.measurable (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext x
    simp only [Function.comp_apply, zero_add, toEuclideanCLM_toLp, he]
    rfl
  · intro z
    have hsymm : L⁻¹.IsSymm :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).isHermitian.inv.isSymm
    have hinv : e.symm z = L⁻¹ *ᵥ z := by
      apply e.injective
      rw [e.apply_symm_apply, he, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    rw [hinv, ← hL, Matrix.mul_inv_rev, ← mulVec_mulVec]
    have hh := dotProduct_transpose_mulVec L⁻¹ z (L⁻¹ *ᵥ z)
    rw [hsymm.eq] at hh
    simpa only [dotProduct, sq] using hh.symm

end NonlinearVRJP
