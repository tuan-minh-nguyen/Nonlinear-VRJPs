/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Limit.LocalTime
public import NonlinearVRJP.Limit.EqualSample
public import NonlinearVRJP.Limit.FieldExistence
public import NonlinearVRJP.Limit.FieldDensity
import NonlinearVRJP.Provider.OdeExistence

/-!
# Equal initial local times and the pinned Gaussian law

In Corollary 1.4 (`paper/main.tex`, lines 170–179 and 2310–2321), we prove
the limit at each positive time with the centred Gaussian law specified by
the effective resistances in line 173. We also construct such a field and
prove that it vanishes at the starting vertex. We verify its density on the vertices other
than the starting vertex.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

variable {V Ω : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
  {G : SimpleGraph V} [G.LocallyFinite] [DecidableRel G.Adj]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : ℝ}

/-- The law of the limit is the same for every realisation of the centred
Gaussian vector with the covariance in line 173. -/
theorem tendstoInDistribution_equal_localTime_of_covariance
    {Ω' : Type*} [MeasurableSpace Ω'] {L : Measure Ω'} [IsProbabilityMeasure L]
    {ψ : Ω' → V → ℝ} (hconn : G.Connected)
    {θ : ℝ} (hθ : 0 < θ) (hα : 1 < α) (ρ : V)
    (χ : ℕ → G.Dart → ℕ → Ω → ℝ)
    (hind : ∀ n, iIndepFun (fun q : G.Dart × ℕ ↦ χ n q.1 q.2) P)
    (hlaw : ∀ n e k, HasLaw (χ n e k) (expMeasure 1) P)
    (hψ : HasGaussianLaw ψ L) (hp : ∀ i, (∫ ω, ψ ω i ∂L) = 0)
    (hfield : ∀ i j, let R := effectiveResistance G (fun _ ↦ 1)
      (∫ ω, ψ ω i * ψ ω j ∂L) = (R i ρ + R j ρ - R i j) / 2)
    {t : ℝ} (ht : 0 < t) :
    let g := neighborSet_nonempty_of_connected hconn
    let N : ℝ := Fintype.card V
    let k := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)
    let x := fun n ω (t : ℝ) v ↦ localTime g (fun u ↦ u ^ α) (fun _ ↦ k n * θ)
      ρ (fun e l ↦ χ (n+1) e l ω) v (k n * t) / k n
    let σ := Real.sqrt (2 / (3 * α - 1) * (θ ^ (1 - 3 * α) - (θ + t / N) ^ (1 - 3 * α)))
    TendstoInDistribution
      (fun n ω v ↦ k n ^ ((α + 1) / 2) * (x n ω t v - θ - t / N)) atTop
      (fun ω v ↦ (θ + t / N) ^ α * σ * (ψ ω v - (∑ u, ψ ω u) / N)) (fun _ ↦ P) L := by
  intro g N k x σ
  obtain ⟨y, hy₀, hy⟩ := Provider.exists_ode_solution (fun _ : V ↦ θ) (fun _ ↦ hθ) α hα
  let T : ℝ≥0 := ⟨t, ht.le⟩
  obtain ⟨Q, hQ, hU, hz, hc, -, hd⟩ :=
    exists_gaussian_limit_localTime_samples hconn (fun _ ↦ hθ) hα ρ
      (y := y) ⟨hy₀, hy⟩ χ hind hlaw (T := T) (τ := fun _ : Unit ↦ T) ht (fun _ ↦ le_rfl)
  have hc' (i j : V) := hc ((), i) ((), j)
  simp only [min_self] at hc'
  have hlim := tendstoInDistribution_equal_sample (U := id) (Q := Q)
    (X := fun n ω (p : Unit × V) ↦ k n ^ ((α + 1) / 2) * (x n ω t p.2 - y t p.2))
    hconn ρ hθ hα ht.le hy₀ hy hU hψ (fun i ↦ hz ((), i)) hp hc' hfield hd
  have hyt (v : V) : y t v = θ + t / N := ode_eq_of_eq_const hθ hα hy₀ hy ht.le v
  simpa only [hyt, sub_add_eq_sub_sub] using hlim

/-- We choose a single pinned Gaussian field for all the fixed-time limits.
The assertion concerns marginal distributions at individual times. -/
theorem exists_pinned_gaussian_localTime_limit (hconn : G.Connected)
    {θ : ℝ} (hθ : 0 < θ) (hα : 1 < α) (ρ : V)
    (χ : ℕ → G.Dart → ℕ → Ω → ℝ)
    (hind : ∀ n, iIndepFun (fun q : G.Dart × ℕ ↦ χ n q.1 q.2) P)
    (hlaw : ∀ n e k, HasLaw (χ n e k) (expMeasure 1) P) :
    let g := neighborSet_nonempty_of_connected hconn
    let N : ℝ := Fintype.card V
    let k := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)
    let x := fun n ω (t : ℝ) v ↦ localTime g (fun u ↦ u ^ α) (fun _ ↦ k n * θ)
      ρ (fun e l ↦ χ (n+1) e l ω) v (k n * t) / k n
    ∃ L : Measure (Unit × V → ℝ), ∃ _ : IsProbabilityMeasure L, ∃ ψ : (Unit × V → ℝ) → V → ℝ,
      HasGaussianLaw ψ L ∧ (∀ᵐ ω ∂L, ψ ω ρ = 0) ∧ (∀ i, (∫ ω, ψ ω i ∂L) = 0) ∧
      (∀ i j, let R := effectiveResistance G (fun _ ↦ 1)
        (∫ ω, ψ ω i * ψ ω j ∂L) = (R i ρ + R j ρ - R i j) / 2) ∧
      (∃ c > (0 : ℝ), L.map (fun ω (i : {v : V // v ≠ ρ}) ↦ ψ ω i) =
        volume.withDensity (fun z ↦ ENNReal.ofReal (c * Real.exp (-pinnedEnergy G ρ z / 2)))) ∧
      ∀ t > (0 : ℝ),
        let σ := Real.sqrt (2 / (3 * α - 1) * (θ ^ (1 - 3 * α) - (θ + t / N) ^ (1 - 3 * α)))
        TendstoInDistribution
          (fun n ω v ↦ k n ^ ((α + 1) / 2) * (x n ω t v - θ - t / N)) atTop
          (fun ω v ↦ (θ + t / N) ^ α * σ * (ψ ω v - (∑ u, ψ ω u) / N)) (fun _ ↦ P) L := by
  intro g N k x
  obtain ⟨y, hy₀, hy⟩ := Provider.exists_ode_solution (fun _ : V ↦ θ) (fun _ ↦ hθ) α hα
  obtain ⟨L, hL, hU, hz, hc, -, -⟩ :=
    exists_gaussian_limit_localTime_samples hconn (fun _ ↦ hθ) hα ρ
      (y := y) ⟨hy₀, hy⟩ χ hind hlaw (T := 1) (τ := fun _ : Unit ↦ 1)
      zero_lt_one (fun _ ↦ le_rfl)
  have hc' (i j : V) := hc ((), i) ((), j)
  simp only [min_self, NNReal.coe_one] at hc'
  obtain ⟨ψ, hψ, hp, hfield, hpin⟩ := exists_pinned_field_of_equal_sample (U := id)
    (Q := L) hconn ρ hθ hα zero_lt_one hy₀ hy hU (fun i ↦ hz ((), i)) hc'
  exact ⟨L, hL, ψ, hψ, hpin, hp, hfield,
    pinned_density_of_covariance hconn ρ hψ hp hfield, fun _ ht ↦
    tendstoInDistribution_equal_localTime_of_covariance hconn hθ hα ρ χ hind hlaw
      hψ hp hfield ht⟩

end NonlinearVRJP
