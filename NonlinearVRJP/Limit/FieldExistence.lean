/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.GaussianLaw
public import NonlinearVRJP.Analysis.Resistance
import Mathlib.Tactic.Linarith

/-!
# A pinned Gaussian vector with the unit conductance covariance

For Corollary 1.4 in `paper/main.tex`, lines 170–179 and 2310–2321,
we divide the Gaussian vector at a positive observation time by the
strictly positive factor σ(t). We verify the covariance in line 173
and the pinning at the starting vertex.
-/

public section

open Set MeasureTheory ProbabilityTheory

namespace NonlinearVRJP

variable {V Ω' : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] [MeasurableSpace Ω'] {Q : Measure Ω'}
  {U : Ω' → Unit × V → ℝ}

/-- We construct the centred Gaussian vector on the same probability
space as the observation at time t. Its second moment at ρ is zero. -/
theorem exists_pinned_field_of_equal_sample (hconn : G.Connected) (ρ : V)
    {θ α t : ℝ} (hθ : 0 < θ) (hα : 1 < α) (ht : 0 < t)
    {y : ℝ → V → ℝ} (hy₀ : y 0 = fun _ ↦ θ)
    (hy : ∀ s, 0 ≤ s → HasDerivWithinAt y
      (fun v ↦ y s v ^ α / ∑ u, y s u ^ α) (Ici 0) s)
    (hU : HasGaussianLaw U Q) (hz : ∀ i, (∫ ω, U ω ((), i) ∂Q) = 0)
    (hcov : ∀ i j, let R := fun u ↦ effectiveResistance G (fun v ↦ y u v ^ α)
      (∫ ω, U ω ((), i) * U ω ((), j) ∂Q) = ∫ u in (0 : ℝ)..t,
        (R u i ρ + R u j ρ - R u i j) / (∑ v, y u v ^ α)) :
    ∃ ψ : Ω' → V → ℝ, HasGaussianLaw ψ Q ∧
      (∀ i, (∫ ω, ψ ω i ∂Q) = 0) ∧
      (∀ i j, let R := effectiveResistance G (fun _ ↦ 1)
        (∫ ω, ψ ω i * ψ ω j ∂Q) = (R i ρ + R j ρ - R i j) / 2) ∧
      ∀ᵐ ω ∂Q, ψ ω ρ = 0 := by
  have hV := hconn.nonempty
  let N : ℝ := Fintype.card V
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let d := 2 / (3 * α - 1) * (θ ^ (1 - 3 * α) - (θ + t / N) ^ (1 - 3 * α))
  have hd : 0 < d := by
    have hlt := lt_add_of_pos_right θ (div_pos ht hN)
    exact mul_pos (div_pos zero_lt_two (by linarith)) (sub_pos.mpr
      (Real.rpow_lt_rpow_of_neg hθ hlt (by linarith)))
  let σ := Real.sqrt d
  let ψ := fun ω v ↦ σ⁻¹ * U ω ((), v)
  let F : (Unit × V → ℝ) →L[ℝ] (V → ℝ) :=
    ContinuousLinearMap.pi fun v ↦ .proj ((), v)
  have hψ : HasGaussianLaw ψ Q := (hU.map_fun F).fun_smul σ⁻¹
  let R := effectiveResistance G (fun _ ↦ 1)
  have hc (i j : V) : (∫ ω, ψ ω i * ψ ω j ∂Q) = (R i ρ + R j ρ - R i j) / 2 := by
    have he : (∫ ω, U ω ((), i) * U ω ((), j) ∂Q) = d * ((R i ρ + R j ρ - R i j) / 2) := by
      rw [hcov]
      simpa only [min_self] using
        integral_effectiveResistance_eq_of_eq_const hconn hθ hα hy₀ hy ht.le ht.le i j ρ
    unfold ψ
    simp_rw [mul_mul_mul_comm σ⁻¹ _ σ⁻¹, ← sq]
    rw [integral_const_mul, he, inv_pow, show σ ^ 2 = d from Real.sq_sqrt hd.le,
      inv_mul_cancel_left₀ hd.ne']
  refine ⟨ψ, hψ, fun i ↦ ?_, hc, ?_⟩
  · simp only [ψ, integral_const_mul, hz, mul_zero]
  have hm := (hψ.map_fun (.proj ρ)).memLp_two
  have hi : Integrable (fun ω ↦ ψ ω ρ * ψ ω ρ) Q := hm.integrable_mul hm
  have he : (∫ ω, ψ ω ρ * ψ ω ρ ∂Q) = 0 := by
    rw [hc]
    simp [R, effectiveResistance]
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ mul_self_nonneg _) hi).mp he
  filter_upwards [hae] with ω hω
  exact (mul_eq_zero.mp hω).elim id id

end NonlinearVRJP
