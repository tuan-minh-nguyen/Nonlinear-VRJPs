/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.LinearAlgebra.Pi

/-!
# The Gaussian law at a fixed time

For Corollary 1.4 (`paper/main.tex`, lines 2318–2321), we compare Gaussian
vectors indexed by the finite vertex set V. We allow the two vectors to
be defined on different probability spaces. We include singular covariance
matrices, since the Gaussian free field is pinned at a vertex.
-/

public section

open MeasureTheory ProbabilityTheory

namespace NonlinearVRJP

variable {V Ω Ω' : Type*} [Fintype V] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} {X : Ω → V → ℝ} {Y : Ω' → V → ℝ}

/-- We compute the mean and variance of a linear combination of a centred Gaussian vector. -/
lemma gaussian_linear_moments (hX : HasGaussianLaw X P)
    (hx : ∀ i, (∫ ω, X ω i ∂P) = 0) (a : V → ℝ) :
    (∫ ω, ∑ i, a i * X ω i ∂P) = 0 ∧
    Var[fun ω ↦ ∑ i, a i * X ω i; P] =
      ∑ i, ∑ j, a i * (a j * cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P]) := by
  have := hX.isProbabilityMeasure
  let f (i : V) (ω : Ω) := a i * X ω i
  have hf (i : V) : MemLp (f i) 2 P :=
    (hX.map_fun (.proj i)).memLp_two.const_mul (a i)
  have hi (i : V) (_ : i ∈ Finset.univ) : Integrable (f i) P :=
    (hf i).integrable (by simp)
  constructor
  · rw [integral_finsetSum _ hi]
    simp only [f, integral_const_mul, hx, mul_zero, Finset.sum_const_zero]
  · rw [← covariance_self (integrable_finsetSum _ hi).aemeasurable,
      covariance_fun_sum_fun_sum hf hf]
    simp only [f, covariance_const_mul_left, covariance_const_mul_right, mul_left_comm]

/-- Two centred Gaussian vectors with the same covariance matrix have the same law. -/
theorem gaussian_map_eq_of_covariance (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y Q)
    (hx : ∀ i, (∫ ω, X ω i ∂P) = 0) (hy : ∀ i, (∫ ω, Y ω i ∂Q) = 0)
    (hc : ∀ i j, cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] =
      cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; Q]) :
    P.map X = Q.map Y := by
  classical
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  let a (i : V) := L (fun j ↦ if i = j then 1 else 0)
  have hL (x : V → ℝ) : L x = ∑ i, a i * x i := by
    simpa only [a, smul_eq_mul, mul_comm] using! L.toLinearMap.pi_apply_eq_sum_univ x
  obtain ⟨hm, hv⟩ := gaussian_linear_moments hX hx a
  obtain ⟨hm', hv'⟩ := gaussian_linear_moments hY hy a
  rw [hX.charFunDual_map_eq_fun, hY.charFunDual_map_eq_fun]
  simp only [hL, hm, hm', hv, hv', hc]

/-- If the covariances of X are the covariances of Y multiplied by σ²,
then X has the law of σY. We allow any real σ, including zero. -/
theorem gaussian_map_eq_smul_of_covariance (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y Q)
    (hx : ∀ i, (∫ ω, X ω i ∂P) = 0) (hy : ∀ i, (∫ ω, Y ω i ∂Q) = 0)
    {σ : ℝ} (hc : ∀ i j, cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] =
      σ ^ 2 * cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; Q]) :
    P.map X = Q.map (fun ω i ↦ σ * Y ω i) := by
  refine gaussian_map_eq_of_covariance hX (hY.fun_smul σ) hx ?_ ?_
  · intro i
    simp only [integral_const_mul, hy, mul_zero]
  · intro i j
    simp only [covariance_const_mul_left,
      covariance_const_mul_right, hc, sq, mul_assoc]

/-- At a fixed time write Z for the limiting vector and ψ for the pinned
field. Under the second moment identity in line 2318 we can take either sign
for the scalar in the equality in law of lines 2320–2321. -/
theorem gaussian_fixed_field {Z : Ω → V → ℝ} {ψ : Ω' → V → ℝ}
    (hZ : HasGaussianLaw Z P) (hψ : HasGaussianLaw ψ Q)
    (hz : ∀ i, (∫ ω, Z ω i ∂P) = 0) (hp : ∀ i, (∫ ω, ψ ω i ∂Q) = 0)
    {σ : ℝ} (hc : ∀ i j, (∫ ω, Z ω i * Z ω j ∂P) =
      σ ^ 2 * (∫ ω, ψ ω i * ψ ω j ∂Q)) :
    P.map Z = Q.map (fun ω i ↦ σ * ψ ω i) ∧
    P.map Z = Q.map (fun ω i ↦ -σ * ψ ω i) := by
  have hcov (i j : V) : cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] =
      σ ^ 2 * cov[fun ω ↦ ψ ω i, fun ω ↦ ψ ω j; Q] := by
    simp only [covariance, hz, hp, sub_zero, hc]
  exact ⟨gaussian_map_eq_smul_of_covariance hZ hψ hz hp hcov,
    gaussian_map_eq_smul_of_covariance hZ hψ hz hp (σ := -σ)
      (fun i j ↦ by rw [neg_sq, hcov])⟩

end NonlinearVRJP
