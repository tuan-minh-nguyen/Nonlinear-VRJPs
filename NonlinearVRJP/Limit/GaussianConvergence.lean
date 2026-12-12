/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.GaussianLaw
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Convergence to a centred Gaussian vector

In Theorem 1.3 (`paper/main.tex`, lines 2286–2292), the index set can consist of
pairs of vertices and times. We apply Lévy's continuity theorem in Euclidean space
and allow the covariance matrix to be singular.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology RealInnerProductSpace

namespace NonlinearVRJP

variable {ι Ω Ω' : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {X : ℕ → Ω → ι → ℝ} {Z : Ω' → ι → ℝ} {R : ι → ι → ℝ}

/-- We identify a Gaussian limit from the characteristic functions of all linear combinations. -/
theorem tendstoInDistribution_of_gaussian_charFun
    (hX : ∀ n, AEMeasurable (X n) P) (hZ : HasGaussianLaw Z Q)
    (hz : ∀ i, (∫ ω, Z ω i ∂Q) = 0)
    (hR : ∀ i j, (∫ ω, Z ω i * Z ω j ∂Q) = R i j)
    (h : ∀ w : ι → ℝ, Tendsto (fun n ↦ ∫ ω,
        Complex.exp (↑(∑ i, w i * X n ω i) * Complex.I) ∂P) atTop
      (𝓝 (Complex.exp (-(↑(∑ i, ∑ j, (w i * w j) * R i j) : ℂ) / 2)))) :
    TendstoInDistribution X atTop Z (fun _ ↦ P) Q := by
  let e := (EuclideanSpace.equiv ι ℝ).symm
  have hX' (n : ℕ) : AEMeasurable (fun ω ↦ e (X n ω)) P :=
    e.continuous.measurable.comp_aemeasurable (hX n)
  have hZ' : HasGaussianLaw (fun ω ↦ e (Z ω)) Q := hZ.map_fun e.toContinuousLinearMap
  have hd : TendstoInDistribution (fun n ω ↦ e (X n ω)) atTop
      (fun ω ↦ e (Z ω)) (fun _ ↦ P) Q := by
    refine .of_tendsto_charFun hX' hZ'.aemeasurable fun w ↦ ?_
    have he (x : ι → ℝ) : ⟪w, e x⟫ = ∑ i, w i * x i := by
      simp only [PiLp.inner_apply, Real.inner_apply]
      rfl
    obtain ⟨hm, hv⟩ := gaussian_linear_moments hZ hz w.ofLp
    have hc (i j : ι) : cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; Q] = R i j := by
      simp only [covariance, hz, sub_zero, hR]
    rw [hZ'.charFun_map_eq]
    simp only [he, hm, hv, hc, Complex.ofReal_zero, zero_mul, zero_sub, ← mul_assoc, ← neg_div]
    refine (h w.ofLp).congr fun n ↦ ?_
    rw [charFun_apply, integral_map (hX' n) (by fun_prop)]
    simp only [real_inner_comm w _, he]
  simpa only [Function.comp_def, e.symm_apply_apply] using hd.continuous_comp e.symm.continuous

end NonlinearVRJP
