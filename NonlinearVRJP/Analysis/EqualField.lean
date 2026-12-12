/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.GaussianLaw
public import NonlinearVRJP.Analysis.Resistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Identification of the limiting field at a fixed time

In Corollary 1.4 (`paper/main.tex`, lines 159–179 and 2310–2321) we
apply the linear transformation of Theorem 1.3 to the centred Gaussian
vector at time t. We prove equality in distribution with the rescaled
Gaussian free field after subtracting the spatial average. We take
the two covariance formulas from lines 160 and 173 as the specifications
of the Gaussian vectors. We do not require a common probability space.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

variable {V Ω Ω' : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} {Z : Ω → V → ℝ} {ψ : Ω' → V → ℝ}

/-- For equal initial local times the weighted average in line 166
reduces to the ordinary average. The symmetry of the Gaussian law
accounts for the sign in the limit. -/
theorem map_fluctuation_eq_centered_field (hconn : G.Connected) (ρ : V)
    {θ α t : ℝ} (hθ : 0 < θ) (hα : 1 < α) (ht : 0 ≤ t)
    {y : ℝ → V → ℝ} (hy₀ : y 0 = fun _ ↦ θ)
    (hy : ∀ s, 0 ≤ s → HasDerivWithinAt y
      (fun v ↦ y s v ^ α / ∑ u, y s u ^ α) (Ici 0) s)
    (hZ : HasGaussianLaw Z P) (hψ : HasGaussianLaw ψ Q)
    (hz : ∀ i, (∫ ω, Z ω i ∂P) = 0) (hp : ∀ i, (∫ ω, ψ ω i ∂Q) = 0)
    (hcov : ∀ i j, let R := fun u ↦ effectiveResistance G (fun v ↦ y u v ^ α)
      (∫ ω, Z ω i * Z ω j ∂P) = ∫ u in (0 : ℝ)..t,
        (R u i ρ + R u j ρ - R u i j) / (∑ v, y u v ^ α))
    (hfield : ∀ i j, let R := effectiveResistance G (fun _ ↦ 1)
      (∫ ω, ψ ω i * ψ ω j ∂Q) = (R i ρ + R j ρ - R i j) / 2) :
    let N : ℝ := Fintype.card V
    let σ := Real.sqrt (2 / (3 * α - 1) * (θ ^ (1 - 3 * α) - (θ + t / N) ^ (1 - 3 * α)))
    P.map (fun ω v ↦ -(y t v ^ α) *
      (Z ω v - (∑ u, y t u ^ α * Z ω u) / (∑ u, y t u ^ α))) =
      Q.map (fun ω v ↦ (θ + t / N) ^ α * σ * (ψ ω v - (∑ u, ψ ω u) / N)) := by
  intro N σ
  have hV := hconn.nonempty
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hsecond (i j : V) : (∫ ω, Z ω i * Z ω j ∂P) =
      σ ^ 2 * (∫ ω, ψ ω i * ψ ω j ∂Q) := by
    unfold σ
    rw [hcov, hfield, Real.sq_sqrt (variance_factor_nonneg hθ hα hN ht)]
    simpa only [min_self] using
      integral_effectiveResistance_eq_of_eq_const hconn hθ hα hy₀ hy ht ht i j ρ
  have hlaw := (gaussian_fixed_field hZ hψ hz hp hsecond).2
  have hmeas : AEMeasurable (fun ω i ↦ -σ * ψ ω i) Q := (hψ.fun_smul (-σ)).aemeasurable
  let F := fun (x : V → ℝ) v ↦ -(y t v ^ α) *
    (x v - (∑ u, y t u ^ α * x u) / (∑ u, y t u ^ α))
  have hF : Measurable F := by unfold F; fun_prop
  change P.map (F ∘ Z) = _
  rw [← hF.aemeasurable.map_map_of_aemeasurable hZ.aemeasurable, hlaw,
    hF.aemeasurable.map_map_of_aemeasurable hmeas]
  have hy' := ode_eq_of_eq_const hθ hα hy₀ hy ht
  have hw := Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg hθ (div_nonneg ht hN.le)) α
  apply congrArg (fun f : Ω' → V → ℝ ↦ Q.map f)
  funext ω v
  simp only [Function.comp_apply, F, hy', Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  unfold N at hN hw ⊢
  field_simp
  ring

end NonlinearVRJP
