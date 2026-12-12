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
with continuous bracket, we observe the processes at integer times. We
allow a positive integer multiple of the scale and upper and lower bounds
on the remaining quadratic variation. We then take a countable union.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace NonlinearVRJP

/-- For each target z measurable at time zero, the probability of convergence
of M + R to z on Γ is zero. -/
theorem ZeroDriftConditions.measure_tendsto_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {Γ : Set Ω}
    {M R B σ : ℝ≥0 → Ω → ℝ} {α : ℝ≥0 → ℝ} {τ : ℝ≥0 → ℝ≥0}
    (h : ZeroDriftConditions P ℱ Γ M R B σ α τ) {z : Ω → ℝ}
    (hz : Measurable[ℱ 0] z) :
    P (Γ ∩ {ω | Tendsto (fun t ↦ M t ω + R t ω - z ω) atTop (𝓝 0)}) = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  have hΓ : MeasurableSet Γ := (show (⨆ j, ℱ j) ≤ mΩ from iSup_le ℱ.le) _ h.event
  let 𝒟 : Filtration ℕ mΩ :=
    ⟨fun n ↦ ℱ n, fun _ _ hnk ↦ ℱ.mono (Nat.cast_le.mpr hnk), fun n ↦ ℱ.le n⟩
  let a := fun (l : ℕ) (s : ℝ≥0) ↦ ((l : ℝ) + 1) * α s
  let H (l n : ℕ) := observationSupport P (ℱ n) Γ ∩ {ω | σ n ω ≤ a l n ^ 2}
  let G (l m : ℕ) (δ : ℝ) (n k : ℕ) :=
    {ω | (1 / ((m : ℝ) + 1)) * a l n ^ 2 ≤ B k ω - B n ω ∧
      B k ω - B n ω < ((m : ℝ) + 1) * a l n ^ 2 ∧ |M k ω + R n ω - z ω| ≤ δ * a l n}
  have hH (l n : ℕ) : MeasurableSet[𝒟 n] (H l n) :=
    (measurableSet_observationSupport P (ℱ n) Γ).inter
      (measurableSet_le (h.bound n).measurable measurable_const)
  have hs (n : ℕ) : ℱ n ≤ ⨆ j, 𝒟 j := le_iSup (fun j ↦ 𝒟 j) n
  have hB (n : ℕ) : Measurable[⨆ j, 𝒟 j] (B n) :=
    ((h.predictable.stronglyAdapted n).mono (hs n)).measurable
  have hG (l m : ℕ) (δ : ℝ) (n k : ℕ) : MeasurableSet[⨆ j, 𝒟 j] (G l m δ n k) := by
    have hD := (hB k).sub (hB n)
    have hM := ((h.adaptedM k).mono (hs k)).measurable
    have hR := ((h.adapted n).mono (hs n)).measurable
    have hz' := hz.mono ((ℱ.mono (show (0 : ℝ≥0) ≤ n from bot_le)).trans (hs n)) le_rfl
    exact (measurableSet_le measurable_const hD).inter
      ((measurableSet_lt hD measurable_const).inter
        (measurableSet_le (continuous_abs.measurable.comp
          ((hM.add hR).sub hz')) measurable_const))
  have hexcl (l m : ℕ) : ∀ᵐ ω ∂P, ¬ ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n in atTop, ω ∈ H l n ∧ ∀ᶠ k in atTop, ω ∈ G l m δ n k := by
    have hC : 0 < (m : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) zero_lt_one
    obtain ⟨δ, hδ, ε, hε, herr⟩ := h.exists_observation_error hz
      (a := a l) (fun t ↦ mul_pos (by positivity) (h.scale.1 t)) (one_div_pos.mpr hC) hC
    have hle : (⨆ j, 𝒟 j) ≤ mΩ := iSup_le 𝒟.le
    have he := ae_not_eventually_of_observed_error (P := P) 𝒟 (hH l) (hG l m δ) hε
      (fun n k hnk A hA hs' hp ↦
        herr n k (Nat.cast_le.mpr hnk) A hA hs' hp (hle _ (hG l m δ n k)))
    exact he.mono fun _ hn hall ↦ hn (hall δ hδ)
  have hsupp (n : ℕ) := ae_mem_observationSupport (P := P) (ℱ.le n) hΓ
  filter_upwards [ae_all_iff.mpr (fun l ↦ ae_all_iff.mpr (hexcl l)), h.variation, h.bracket,
    h.tail, ae_all_iff.mpr hsupp] with ω hω hr hb ht hsω
  rintro ⟨hmem, hlim⟩
  obtain ⟨l, m, hm⟩ := eventually_observation_bounds (M := fun t ↦ M t ω)
    (h.increasing ω).2.2 hr.2.1 h.scale h.timeChange (hb hmem) (ht hmem) hlim
  apply hω l m
  intro δ hδ
  exact (hm δ hδ).mono fun n hn ↦ ⟨⟨hsω n hmem, hn.1⟩, hn.2⟩

/-- If convergence holds almost surely on Γ, we may therefore exclude Γ. -/
theorem ZeroDriftConditions.ae_not_mem {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {Γ : Set Ω}
    {M R B σ : ℝ≥0 → Ω → ℝ} {α : ℝ≥0 → ℝ} {τ : ℝ≥0 → ℝ≥0}
    (h : ZeroDriftConditions P ℱ Γ M R B σ α τ) {z : ℝ}
    (hl : ∀ᵐ ω ∂P, ω ∈ Γ → Tendsto (fun t ↦ M t ω + R t ω - z) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ω ∉ Γ := by
  have hzero := h.measure_tendsto_zero (measurable_const (a := z))
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero, hl] with ω hω hlim hmem
  exact hω ⟨hmem, hlim hmem⟩

end NonlinearVRJP
