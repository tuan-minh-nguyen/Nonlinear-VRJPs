/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.EqualField
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# The fluctuation limit at one time for equal initial local times

For Corollary 1.4 in `paper/main.tex`, lines 170–179 and 2310–2321,
we take a single observation time in the finite-dimensional convergence
of Theorem 1.3. We identify the limit in terms of the centred Gaussian
field with the covariance in line 173.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter

namespace NonlinearVRJP

variable {V Ω Ω' Ω'' : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {L : Measure Ω''} [IsProbabilityMeasure L]
  {U : Ω' → Unit × V → ℝ} {ψ : Ω'' → V → ℝ} {X : ℕ → Ω → Unit × V → ℝ}

/-- We project onto the unique observation time and replace the limiting
law by that of the rescaled field with its spatial average subtracted. -/
theorem tendstoInDistribution_equal_sample (hconn : G.Connected) (ρ : V)
    {θ α t : ℝ} (hθ : 0 < θ) (hα : 1 < α) (ht : 0 ≤ t)
    {y : ℝ → V → ℝ} (hy₀ : y 0 = fun _ ↦ θ)
    (hy : ∀ s, 0 ≤ s → HasDerivWithinAt y
      (fun v ↦ y s v ^ α / ∑ u, y s u ^ α) (Ici 0) s)
    (hU : HasGaussianLaw U Q) (hψ : HasGaussianLaw ψ L)
    (hz : ∀ i, (∫ ω, U ω ((), i) ∂Q) = 0) (hp : ∀ i, (∫ ω, ψ ω i ∂L) = 0)
    (hcov : ∀ i j, let R := fun u ↦ effectiveResistance G (fun v ↦ y u v ^ α)
      (∫ ω, U ω ((), i) * U ω ((), j) ∂Q) = ∫ u in (0 : ℝ)..t,
        (R u i ρ + R u j ρ - R u i j) / (∑ v, y u v ^ α))
    (hfield : ∀ i j, let R := effectiveResistance G (fun _ ↦ 1)
      (∫ ω, ψ ω i * ψ ω j ∂L) = (R i ρ + R j ρ - R i j) / 2)
    (h : TendstoInDistribution X atTop (fun ω (p : Unit × V) ↦ -(y t p.2 ^ α) *
      (U ω p - (∑ u, y t u ^ α * U ω (p.1, u)) / (∑ u, y t u ^ α))) (fun _ ↦ P) Q) :
    let N : ℝ := Fintype.card V
    let σ := Real.sqrt (2 / (3 * α - 1) * (θ ^ (1 - 3 * α) - (θ + t / N) ^ (1 - 3 * α)))
    TendstoInDistribution (fun n ω v ↦ X n ω ((), v)) atTop
      (fun ω v ↦ (θ + t / N) ^ α * σ * (ψ ω v - (∑ u, ψ ω u) / N)) (fun _ ↦ P) L := by
  intro N σ
  let F : (Unit × V → ℝ) →L[ℝ] (V → ℝ) :=
    ContinuousLinearMap.pi fun v ↦ .proj ((), v)
  have hZ : HasGaussianLaw (fun ω v ↦ U ω ((), v)) Q := hU.map_fun F
  have he := map_fluctuation_eq_centered_field hconn ρ hθ hα ht hy₀ hy hZ hψ hz hp hcov hfield
  have hd := h.continuous_comp F.continuous
  let g := fun (x : V → ℝ) v ↦ (θ + t / N) ^ α * σ * (x v - (∑ u, x u) / N)
  have hg : Measurable g := by unfold g; fun_prop
  refine ⟨hd.forall_aemeasurable, hg.comp_aemeasurable hψ.aemeasurable, ?_⟩
  rw! [← he]
  exact hd.tendsto

end NonlinearVRJP
