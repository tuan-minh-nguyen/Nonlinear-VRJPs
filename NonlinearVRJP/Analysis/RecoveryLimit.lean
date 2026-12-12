/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniform convergence in probability of the recovery error

For `paper/main.tex`, lines 2294–2307, we bound the error E in recovering
the fluctuations of local times by the squared norm of the vector Z of
fluctuations of differences of Φ, divided by a scale r tending to infinity.
We work with outer probabilities, so we need no measurability assumption
on the supremum over time.
-/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace NonlinearVRJP

/-- For any fixed tolerance we first choose a common bound L for the
entries of Z up to the additive error C / r. Outside the union of
the exceptional events, the recovery error is at most B (C + L)² / r
as soon as r is at least one. -/
theorem tendsto_measure_recovery_error {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ} {r : ℕ → ℝ}
    {Z : ℕ → Ω → ℝ → V → ℝ} {E : ℕ → Ω → ℝ → ℝ} {C B : ℝ}
    (hC : 0 < C) (hB : 0 < B) (hr : Tendsto r atTop atTop)
    (htail : ∀ n : ℕ, 0 < n → ∀ i : V, ∀ L : ℝ, 0 < L →
      P.real {ω | ∃ t ∈ Icc 0 T, C / r n + L < |Z n ω t i|} ≤ C / L ^ 2)
    (herr : ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < n → ∀ t ∈ Icc 0 T,
      r n * E n ω t ≤ B * ‖Z n ω t‖ ^ 2)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P {ω | ∃ t ∈ Icc 0 T, ε < E n ω t}) atTop (𝓝 0) := by
  let A (n : ℕ) := {ω | ∃ t ∈ Icc 0 T, ε < E n ω t}
  suffices h : Tendsto (fun n ↦ P.real (A n)) atTop (𝓝 0) by
    simpa only [ofReal_measureReal (measure_ne_top P _), ENNReal.ofReal_zero]
      using ENNReal.tendsto_ofReal h
  refine tendsto_order.mpr ⟨fun _ ha ↦
    Eventually.of_forall fun _ ↦ ha.trans_le measureReal_nonneg, ?_⟩
  intro δ hδ
  have hlim : Tendsto (fun L : ℝ ↦ C / L ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have hsum := tendsto_finsetSum (Finset.univ : Finset V) (fun _ _ ↦ hlim)
  rw [Finset.sum_const_zero] at hsum
  obtain ⟨L, hL, hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hsum.eventually (gt_mem_nhds hδ))).exists
  filter_upwards [eventually_gt_atTop (0 : ℕ), hr.eventually (eventually_ge_atTop 1),
    hr.eventually (eventually_ge_atTop (B * (C + L) ^ 2 / ε))] with n hn hr₁ hrε
  let D (i : V) := {ω | ∃ t ∈ Icc 0 T, C / r n + L < |Z n ω t i|}
  have hsub : A n ≤ᵐ[P] ⋃ i, D i := by
    filter_upwards [herr] with ω hω
    rintro ⟨t, ht, he⟩
    by_contra h
    have hZ : ‖Z n ω t‖ ≤ C + L := by
      rw [pi_norm_le_iff_of_nonneg (add_pos hC hL).le]
      intro i
      rw [Real.norm_eq_abs]
      exact (le_of_not_gt fun hi ↦ h (mem_iUnion.mpr ⟨i, t, ht, hi⟩)).trans
        (add_le_add_left (div_le_self hC.le hr₁) L)
    have hle := (hω n hn t ht).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hZ 2) hB.le)
    exact (mul_lt_mul_of_pos_left he (zero_lt_one.trans_le hr₁)).not_ge
      (hle.trans ((div_le_iff₀ hε).mp hrε))
  exact lt_of_le_of_lt ((ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub)).trans
    ((measureReal_iUnion_fintype_le D).trans (Finset.sum_le_sum fun i _ ↦
      htail n hn i L hL))) hsmall

end NonlinearVRJP
