/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Ring

/-!
# Choosing a localizing time for a fixed horizon

For Proposition 4.1 (`paper/main.tex`, lines 612–658), we restrict the
event G to paths on which the localizing time is at least T. We choose
the index so that the probability of the discarded paths is at most
half the allowed error.
-/

public section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace NonlinearVRJP

/-- For a sequence of random times tending to infinity almost surely,
we choose one index at which the error bound on A still holds after
restricting G to paths for which the localizing time is at least T. -/
theorem exists_localizing_index {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : ℕ → Ω → WithTop ℝ≥0}
    (hm : ∀ (n : ℕ) (T : ℝ≥0), MeasurableSet {ω | (T : WithTop ℝ≥0) ≤ L n ω})
    (hl : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ᶠ n in atTop, (T : WithTop ℝ≥0) ≤ L n ω) (T : ℝ≥0)
    {A G : Set Ω} {ε : ℝ} (hε : 0 < ε) (hpos : 0 < P.real A)
    (hbad : P.real (A \ G) ≤ (ε / 2) * P.real A) :
    ∃ n, P.real (A \ (G ∩ {ω | (T : WithTop ℝ≥0) ≤ L n ω})) ≤ ε * P.real A := by
  let D (n : ℕ) := {ω | (T : WithTop ℝ≥0) ≤ L n ω}ᶜ
  let f (n : ℕ) := (D n).indicator (fun _ ↦ (1 : ℝ))
  have hD (n) : MeasurableSet (D n) := (hm n T).compl
  have ht : Tendsto (fun n ↦ ∫ ω, f n ω ∂P) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ (measurable_const.indicator (hD n)).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro n
      exact ae_of_all P fun ω ↦ by by_cases h : ω ∈ D n <;> simp [f, h]
    · filter_upwards [hl] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω T] with n hn
      exact (indicator_of_notMem (show ω ∉ D n from not_not.mpr hn) _).symm
  have hz : Tendsto (fun n ↦ P.real (D n)) atTop (𝓝 0) := by
    simpa only [f, integral_indicator (hD _), setIntegral_const, smul_eq_mul, mul_one,
      integral_zero] using ht
  obtain ⟨n, hn⟩ := (hz.eventually (gt_mem_nhds (mul_pos (half_pos hε) hpos))).exists
  refine ⟨n, ?_⟩
  calc
    _ ≤ P.real ((A \ G) ∪ D n) := by
      refine measureReal_mono ?_
      rintro ω ⟨ha, hb⟩
      by_cases h : ω ∈ G
      · exact Or.inr fun he ↦ hb ⟨h, he⟩
      · exact Or.inl ⟨ha, h⟩
    _ ≤ P.real (A \ G) + P.real (D n) := measureReal_union_le _ _
    _ ≤ (ε / 2) * P.real A + (ε / 2) * P.real A := add_le_add hbad hn.le
    _ = _ := by ring

end NonlinearVRJP
