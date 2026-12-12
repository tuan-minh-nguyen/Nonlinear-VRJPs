/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.IdentDistrib

/-!
# Uniqueness of the law of a pinned field

In Corollary 1.4 (`paper/main.tex`, lines 170–173), we specify the law by
a density up to a positive normalising constant on the vertices other
than the pinned vertex. We compare the total masses and then restore
the value zero at the pinned vertex.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace NonlinearVRJP

private lemma eq_of_proportional_density {E : Type*} [MeasureSpace E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c d : ℝ} (f : E → ℝ)
    (hc : 0 < c) (hd : 0 < d)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (c * f x)))
    (hν : ν = volume.withDensity (fun x ↦ ENNReal.ofReal (d * f x))) :
    μ = ν := by
  have he : μ = ENNReal.ofReal (c / d) • ν := by
    rw [hμ, hν, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext x
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (div_pos hc hd).le,
      ← mul_assoc, div_mul_cancel₀ _ hd.ne']
  have hone : ENNReal.ofReal (c / d) = 1 := by
    have h := congrArg (fun m : Measure E ↦ m univ) he
    simpa only [smul_apply, measure_univ, smul_eq_mul, mul_one] using h.symm
  rw [he, hone, one_smul]

/-- If two probability densities off the pinned vertex are positive
multiples of the same function, then the two pinned fields have the same law. -/
theorem identDistrib_of_pinned_density {V Ω Ω' : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ψ : Ω → V → ℝ} {ξ : Ω' → V → ℝ}
    (ρ : V) (f : ({v : V // v ≠ ρ} → ℝ) → ℝ) {c d : ℝ}
    (hψ : AEMeasurable ψ P) (hξ : AEMeasurable ξ Q)
    (hp : ∀ᵐ ω ∂P, ψ ω ρ = 0) (hq : ∀ᵐ ω ∂Q, ξ ω ρ = 0)
    (hc : 0 < c) (hd : 0 < d)
    (hP : P.map (fun ω (i : {v : V // v ≠ ρ}) ↦ ψ ω i) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (c * f x)))
    (hQ : Q.map (fun ω (i : {v : V // v ≠ ρ}) ↦ ξ ω i) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (d * f x))) :
    IdentDistrib ψ ξ P Q := by
  let R := fun (z : V → ℝ) (i : {v : V // v ≠ ρ}) ↦ z i
  let F := fun (z : {v : V // v ≠ ρ} → ℝ) (v : V) ↦ if h : v = ρ then 0 else z ⟨v, h⟩
  have hR : Measurable R := Measurable.of_eval fun i ↦ measurable_pi_apply _
  have hF : Measurable F := by
    refine Measurable.of_eval fun v ↦ ?_
    by_cases hv : v = ρ
    · simp only [F, dite_eq_left hv]
      exact measurable_const
    · simp only [F, dite_eq_right hv]
      exact measurable_pi_apply _
  have he (z : V → ℝ) (hz : z ρ = 0) : z = F (R z) := by
    funext v
    by_cases hv : v = ρ
    · simp [F, hv, hz]
    · simp [F, R, hv]
  have hu := hR.comp_aemeasurable hψ
  have hv := hR.comp_aemeasurable hξ
  have := (Measure.isProbabilityMeasure_map_iff hu).mpr inferInstance
  have := (Measure.isProbabilityMeasure_map_iff hv).mpr inferInstance
  have hh : IdentDistrib (R ∘ ψ) (R ∘ ξ) P Q :=
    ⟨hu, hv, eq_of_proportional_density f hc hd hP hQ⟩
  exact (IdentDistrib.of_ae_eq hψ (hp.mono fun _ h ↦ he _ h)).trans
    ((hh.comp hF).trans (IdentDistrib.of_ae_eq hξ (hq.mono fun _ h ↦ he _ h)).symm)

end NonlinearVRJP
