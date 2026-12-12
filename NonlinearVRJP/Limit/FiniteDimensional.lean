/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Limit.Characteristic
public import NonlinearVRJP.Limit.GaussianConvergence
public import NonlinearVRJP.Limit.GaussianExistence
import NonlinearVRJP.Limit.Projection
import NonlinearVRJP.Limit.ProjectionBounds

/-!
# Joint laws of martingales at deterministic times

In the finite-dimensional part of the argument of Rebolledo cited in
`paper/main.tex`, lines 2286–2292, we consider all real linear combinations
of observations. We allow repeated times and repeated martingales.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

variable {ι Ω : Type*} [Fintype ι] [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- For the bracket of a stopped linear combination, we sum the limiting
covariations at the earlier of each pair of stopping times. -/
theorem tendstoInMeasure_stopped_covariation {T : ℝ≥0}
    {H : ℕ → ι → ι → ℝ≥0 → Ω → ℝ} {R : ι → ι → ℝ≥0 → ℝ}
    (h : ∀ i j, ∀ ε > (0 : ℝ), Tendsto (fun n ↦ P {ω | ∃ t : ℝ≥0, (t : ℝ) ≤ T ∧ ε <
      |H n i j t ω - R i j t|}) atTop (𝓝 0)) (τ : ι → ℝ≥0) (w : ι → ℝ) :
    TendstoInMeasure P
      (fun n ω ↦ ∑ i, ∑ j, (w i * w j) * H n i j (min T (min (τ i) (τ j))) ω) atTop
      (fun _ ↦ ∑ i, ∑ j, (w i * w j) * R i j (min T (min (τ i) (τ j)))) := by
  let u (i j : ι) := min T (min (τ i) (τ j))
  have h₁ (i j : ι) :
      TendstoInMeasure P (fun n ω ↦ H n i j (u i j) ω) atTop (fun _ ↦ R i j (u i j)) := by
    refine tendstoInMeasure_iff_norm.mpr fun ε hε ↦ ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h i j (ε / 2) (half_pos hε)) (fun _ ↦ bot_le) fun n ↦ measure_mono ?_
    intro ω hω
    refine ⟨u i j, show u i j ≤ T from min_le_left _ _, ?_⟩
    rw [← Real.norm_eq_abs]
    exact (half_lt_self hε).trans_le hω
  have h₂ (i : ι) := tendstoInMeasure_sum_const_mul
    (f := fun n j ω ↦ H n i j (u i j) ω) (b := fun j ↦ R i j (u i j)) (h₁ i) w
  simp only [mul_assoc, ← Finset.mul_sum]
  exact tendstoInMeasure_sum_const_mul (f := fun n i ω ↦ ∑ j, w j * H n i j (u i j) ω)
    (b := fun i ↦ ∑ j, w j * R i j (u i j)) h₂ w

variable [IsProbabilityMeasure P]

/-- We evaluate the characteristic function of the vector of observations
at every frequency w. For each pair of indices, the earlier observation
time is the terminal time of their covariation. -/
theorem tendsto_stopped_martingale_charFun {T : ℝ≥0} {r : ℕ → ℝ} {K : ℝ}
    {𝒢 : ℕ → Filtration ℝ≥0 mΩ} {M : ℕ → ι → ℝ≥0 → Ω → ℝ}
    {H : ℕ → ι → ι → ℝ≥0 → Ω → ℝ} {R : ι → ι → ℝ≥0 → ℝ}
    (hM : ∀ n i, Martingale (M n i) (𝒢 n) P)
    (h₂ : ∀ n i t, MemLp (M n i t) 2 P)
    (h₀ : ∀ n i, ∀ᵐ ω ∂P, M n i 0 ω = 0)
    (hH : ∀ n i j, Martingale (fun t ω ↦ M n i t ω * M n j t ω - H n i j t ω) (𝒢 n) P)
    (hr : ∀ n, 0 < r n) (hr' : Tendsto r atTop atTop) (hK : 0 < K)
    (hb : ∀ᵐ ω ∂P, ∀ n i j, H n i j 0 ω = 0 ∧
      ∀ s t : ℝ≥0, s ≤ t → (t : ℝ) ≤ T →
        |H n i j t ω - H n i j s ω| ≤ K * ((t : ℝ) - s) ∧
        |M n i t ω - M n i s ω| ≤ K / r n + K * r n * ((t : ℝ) - s))
    (hR : ∀ i j, ∀ ε > (0 : ℝ), Tendsto (fun n ↦ P {ω | ∃ t : ℝ≥0, (t : ℝ) ≤ T ∧ ε <
      |H n i j t ω - R i j t|}) atTop (𝓝 0))
    {τ : ι → ℝ≥0} (hτ : ∀ i, τ i ≤ T) (w : ι → ℝ) :
    Tendsto (fun n ↦ ∫ ω, Complex.exp (↑(∑ i, w i * M n i (τ i) ω) * Complex.I) ∂P)
      atTop (𝓝 (Complex.exp (-(↑(∑ i, ∑ j, (w i * w j) * R i j (min (τ i) (τ j))) : ℂ) / 2))) := by
  let Y := fun n t ω ↦ ∑ i, w i * M n i (min t (τ i)) ω
  let A := fun n t ω ↦ ∑ i, ∑ j, (w i * w j) * H n i j (min t (min (τ i) (τ j))) ω
  have hm (n : ℕ) := martingale_stopped_projection (hM n) (hH n) (h₂ n) τ w
  have hz (n : ℕ) : ∀ᵐ ω ∂P, Y n 0 ω = 0 ∧ A n 0 ω = 0 := by
    filter_upwards [ae_all_iff.mpr (h₀ n), hb] with ω h h'
    have hh (i j : ι) := (h' n i j).1
    simp [Y, A, h, hh]
  obtain ⟨L, hL, hinc⟩ := exists_stopped_projection_bounds hr hK hb τ w
  have hc := tendsto_martingale_exp (T := T) (M := Y) (A := A)
    (fun n ↦ (hm n).1) (fun n ↦ (hm n).2) hz hr hr' hL hinc
    (tendstoInMeasure_stopped_covariation hR τ w)
  have ht (i : ι) : min T (τ i) = τ i := min_eq_right (hτ i)
  have ht' (i j : ι) : min T (min (τ i) (τ j)) = min (τ i) (τ j) :=
    min_eq_right ((min_le_left _ _).trans (hτ i))
  simpa only [Y, ht, ht'] using hc

omit [IsProbabilityMeasure P] in
/-- A uniform deterministic error tending to zero is negligible in
probability for every finite set of observations. -/
theorem tendstoInMeasure_sub_of_uniform_error {X Y : ℕ → Ω → ι → ℝ} {b : ℕ → ℝ}
    (h : ∀ᵐ ω ∂P, ∀ n i, |X n ω i - Y n ω i| ≤ b n)
    (hb : ∀ n, 0 ≤ b n) (hl : Tendsto b atTop (𝓝 0)) :
    TendstoInMeasure P (X - Y) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  apply tendsto_const_nhds.congr'
  filter_upwards [hl.eventually (gt_mem_nhds hε)] with n hn
  symm
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [h] with ω hω
  simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, not_le]
  exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (hb n)).mpr
    fun i ↦ by simpa only [Pi.sub_apply, Real.norm_eq_abs] using hω n i) hn

/-- We construct a centred Gaussian law and transfer convergence to
observations uniformly approximated by the variables X. -/
theorem exists_gaussian_limit_of_approximation
    {X Y : ℕ → Ω → ι → ℝ} {R : ι → ι → ℝ}
    (hX : ∀ n, AEMeasurable (X n) P) (hY : ∀ n, AEMeasurable (Y n) P)
    (he : TendstoInMeasure P (Y - X) atTop 0)
    (hsymm : ∀ i j, R i j = R j i)
    (h : ∀ w : ι → ℝ, Tendsto (fun n ↦ ∫ ω,
      Complex.exp (↑(∑ i, w i * X n ω i) * Complex.I) ∂P) atTop
      (𝓝 (Complex.exp (-(↑(∑ i, ∑ j, (w i * w j) * R i j) : ℂ) / 2)))) :
    ∃ Q : Measure (ι → ℝ), ∃ _ : IsProbabilityMeasure Q, HasGaussianLaw id Q ∧
      (∀ i, (∫ z, z i ∂Q) = 0) ∧ (∀ i j, (∫ z, z i * z j ∂Q) = R i j) ∧
      TendstoInDistribution Y atTop id (fun _ ↦ P) Q := by
  obtain ⟨Q, hQ, hZ, hz, hR⟩ := exists_gaussian_of_tendsto_charFun hX hsymm h
  have ht := tendstoInDistribution_of_gaussian_charFun hX hZ hz hR h
  exact ⟨Q, hQ, hZ, hz, hR, tendstoInDistribution_of_tendstoInMeasure_sub Y id ht he hY⟩

end NonlinearVRJP
