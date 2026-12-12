/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.ZeroDrift
public import NonlinearVRJP.Nonconvergence.Estimate
public import NonlinearVRJP.Nonconvergence.Density
public import NonlinearVRJP.Nonconvergence.Tail

/-!
# Non-convergence in the case of zero drift

For the case Ψ = 0 of Proposition 4.1 (`paper/main.tex`, lines 612–658)
under the additional bounds in `ZeroDriftConditions`, we observe the
processes at integer times. For each integer m we exclude convergence
with the corresponding upper and lower bounds on the remaining quadratic
variation. We then take the countable union over m.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace NonlinearVRJP

/-- If M + R converges almost surely on Γ to a fixed real number z, then
almost surely the sample point lies outside Γ. -/
theorem ZeroDriftConditions.ae_not_mem {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {Γ : Set Ω}
    {M R B σ : ℝ≥0 → Ω → ℝ} {α : ℝ≥0 → ℝ} {τ : ℝ≥0 → ℝ≥0}
    (h : ZeroDriftConditions P ℱ Γ M R B σ α τ) {z : ℝ}
    (hl : ∀ᵐ ω ∂P, ω ∈ Γ → Tendsto (fun t ↦ M t ω + R t ω - z) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ω ∉ Γ := by
  let 𝒟 : Filtration ℕ mΩ :=
    ⟨fun n ↦ ℱ n, fun _ _ hnk ↦ ℱ.mono (Nat.cast_le.mpr hnk), fun n ↦ ℱ.le n⟩
  let H (n : ℕ) := {ω | σ n ω ≤ α n ^ 2}
  let G (m : ℕ) (δ : ℝ) (n k : ℕ) :=
    {ω | (1 / ((m : ℝ) + 1)) * α n ^ 2 ≤ B k ω - B n ω ∧
      B k ω - B n ω < ((m : ℝ) + 1) * α n ^ 2 ∧ |M k ω + R n ω - z| ≤ δ * α n}
  have hH (n : ℕ) : MeasurableSet[𝒟 n] (H n) :=
    measurableSet_le (h.bound.1 n).measurable measurable_const
  have hs (n : ℕ) : ℱ n ≤ ⨆ j, 𝒟 j := le_iSup (fun j ↦ 𝒟 j) n
  have hB (n : ℕ) : Measurable[⨆ j, 𝒟 j] (B n) :=
    ((h.predictable.stronglyAdapted n).mono (hs n)).measurable
  have hG (m : ℕ) (δ : ℝ) (n k : ℕ) : MeasurableSet[⨆ j, 𝒟 j] (G m δ n k) := by
    have hD := (hB k).sub (hB n)
    have hM := ((h.martingale.stronglyMeasurable k).mono (hs k)).measurable
    have hR := ((h.adapted n).mono (hs n)).measurable
    exact (measurableSet_le measurable_const hD).inter
      ((measurableSet_lt hD measurable_const).inter
        (measurableSet_le (continuous_abs.measurable.comp
          ((hM.add hR).sub measurable_const)) measurable_const))
  have hexcl (m : ℕ) : ∀ᵐ ω ∂P, ¬ ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n in atTop, ω ∈ H n ∧ ∀ᶠ k in atTop, ω ∈ G m δ n k := by
    have hC : 0 < (m : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) zero_lt_one
    obtain ⟨δ, hδ, ε, hε, herr⟩ := h.exists_observation_error z (one_div_pos.mpr hC) hC
    have hle : (⨆ j, 𝒟 j) ≤ mΩ := iSup_le 𝒟.le
    have he := ae_not_eventually_of_observed_error (P := P) 𝒟 hH (hG m δ) hε
      (fun n k hnk A hA hs' hp ↦
        herr n k (Nat.cast_le.mpr hnk) A hA hs' hp (hle _ (hG m δ n k)))
    exact he.mono fun _ hn hall ↦ hn (hall δ hδ)
  filter_upwards [ae_all_iff.mpr hexcl, h.variation, h.bracket, h.tail, hl]
    with ω hω hr hb ht hz
  intro hΓ
  obtain ⟨m, hm⟩ := eventually_observation_bounds (M := fun t ↦ M t ω)
    (h.increasing ω).2.2 hr.2.1 h.scale h.timeChange (hb hΓ) (ht hΓ) (hz hΓ)
  exact hω m hm

end NonlinearVRJP
