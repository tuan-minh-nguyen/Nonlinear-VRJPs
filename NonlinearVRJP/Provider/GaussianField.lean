/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Limit.EqualLocalTime
public import NonlinearVRJP.Limit.PinnedLaw

/-!
# Identification with the field defined by its density

For Corollary 1.4 (`paper/main.tex`, lines 170–179 and 2310–2321), we
take a field with the prescribed density on all vertices other than ρ
and with value zero at ρ. We verify its Gaussian law and its covariance,
and identify the limit of the deviations of the local times for each
positive observation time.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

variable {V Ω : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
  {G : SimpleGraph V} [G.LocallyFinite] [DecidableRel G.Adj]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : ℝ}

/-- We derive the means and covariances from the pinned density and
identify the limiting law for any realisation of the field. -/
theorem Provider.pinned_density_and_localTime_limit (hconn : G.Connected)
    {θ : ℝ} (hθ : 0 < θ) (hα : 1 < α) (ρ : V)
    (χ : ℕ → G.Dart → ℕ → Ω → ℝ)
    (hind : ∀ n, iIndepFun (fun q : G.Dart × ℕ ↦ χ n q.1 q.2) P)
    (hlaw : ∀ n e k, HasLaw (χ n e k) (expMeasure 1) P)
    {Ω' : Type*} [MeasurableSpace Ω'] {L : Measure Ω'} [IsProbabilityMeasure L]
    {ψ : Ω' → V → ℝ} (hψ : AEMeasurable ψ L) (hpin : ∀ᵐ ω ∂L, ψ ω ρ = 0)
    {c : ℝ} (hc : 0 < c)
    (hd : L.map (fun ω (i : {v : V // v ≠ ρ}) ↦ ψ ω i) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (c * Real.exp (-pinnedEnergy G ρ z / 2)))) :
    let g := neighborSet_nonempty_of_connected hconn
    let N : ℝ := Fintype.card V
    let k := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)
    let x := fun n ω (t : ℝ) v ↦ localTime g (fun u ↦ u ^ α) (fun _ ↦ k n * θ)
      ρ (fun e l ↦ χ (n+1) e l ω) v (k n * t) / k n
    HasGaussianLaw ψ L ∧ (∀ i, (∫ ω, ψ ω i ∂L) = 0) ∧
    (∀ i j, let R := effectiveResistance G (fun _ ↦ 1)
      (∫ ω, ψ ω i * ψ ω j ∂L) = (R i ρ + R j ρ - R i j) / 2) ∧
    ∀ t > (0 : ℝ),
      let σ := Real.sqrt (2 / (3 * α - 1) * (θ ^ (1 - 3 * α) - (θ + t / N) ^ (1 - 3 * α)))
      TendstoInDistribution
        (fun n ω v ↦ k n ^ ((α + 1) / 2) * (x n ω t v - θ - t / N)) atTop
        (fun ω v ↦ (θ + t / N) ^ α * σ * (ψ ω v - (∑ u, ψ ω u) / N)) (fun _ ↦ P) L := by
  intro g N k x
  obtain ⟨Q, hQ, ξ, hξ, h₀, hz, hcov, ⟨b, hb, hξd⟩, -⟩ :=
    exists_pinned_gaussian_localTime_limit hconn hθ hα ρ χ hind hlaw
  have hi := identDistrib_of_pinned_density ρ (fun z ↦ Real.exp (-pinnedEnergy G ρ z / 2))
    hψ hξ.aemeasurable hpin h₀ hc hb hd hξd
  have hg : HasGaussianLaw ψ L := ⟨hψ, by rw [hi.map_eq]; exact hξ.isGaussian_map⟩
  have hp (i : V) : (∫ ω, ψ ω i ∂L) = 0 :=
    (hi.comp (measurable_pi_apply i)).integral_eq.trans (hz i)
  have hf (i j : V) : let R := effectiveResistance G (fun _ ↦ 1)
      (∫ ω, ψ ω i * ψ ω j ∂L) = (R i ρ + R j ρ - R i j) / 2 :=
    (hi.comp ((measurable_pi_apply i).mul (measurable_pi_apply j))).integral_eq.trans (hcov i j)
  exact ⟨hg, hp, hf, fun _ ht ↦ tendstoInDistribution_equal_localTime_of_covariance
    hconn hθ hα ρ χ hind hlaw hg hp hf ht⟩

end NonlinearVRJP
