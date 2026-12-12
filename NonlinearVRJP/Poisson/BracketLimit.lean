/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Increments of the predictable quadratic variation up to infinity

For Proposition 4.1(ii)–(iii) (`paper/main.tex`, lines 633–641), we
identify the increments of the bracket on finite and infinite intervals.
We assume integrability on compact intervals and on a neighbourhood
of infinity, as verified on the events of Propositions 5.5 and 5.7.
-/

public section

open Filter Topology MeasureTheory Set Asymptotics
open scoped NNReal

namespace NonlinearVRJP

/-- If the bracket has an integrable density on a neighbourhood of
infinity, then the bracket has a finite limit. We express all increments
in terms of the tail integrals of the density. -/
theorem exists_bracket_limit {f : ℝ → ℝ} {B : ℝ≥0 → ℝ}
    (hloc : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t)
    (htail : ∀ᶠ t in atTop, IntegrableOn f (Ioi t))
    (hB : ∀ s t : ℝ≥0, B t - B s = ∫ u in (s : ℝ)..(t : ℝ), f u) :
    ∃ L : ℝ, Tendsto B atTop (𝓝 L) ∧
      (∀ s : ℝ≥0, L - B s = ∫ u in Ioi (s : ℝ), f u) ∧
      ∀ s t : ℝ≥0, B t - B s = (∫ u in Ioi (s : ℝ), f u) - ∫ u in Ioi (t : ℝ), f u := by
  obtain ⟨r, hr, hi⟩ := ((eventually_ge_atTop 0).and htail).exists
  have h0 : IntegrableOn f (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hr, integrableOn_union]
    exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mp (hloc _ hr), hi⟩
  let F := fun t : ℝ≥0 ↦ ∫ u in Ioi (t : ℝ), f u
  have hinc (s t : ℝ≥0) : B t - B s = F s - F t := by
    rw [hB]
    exact (intervalIntegral.integral_Ioi_sub_Ioi' (h0.mono_set (Ioi_subset_Ioi s.2))
      (h0.mono_set (Ioi_subset_Ioi t.2))).symm
  let L := F 0 + B 0
  have he (s : ℝ≥0) : L - B s = F s := by
    rw [show L = F 0 + B 0 from rfl, ← sub_sub_eq_add_sub, hinc, sub_sub_cancel]
  have ht : Tendsto F atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  refine ⟨L, ?_, he, hinc⟩
  have h := (tendsto_const_nhds (x := L)).sub ht
  rw [sub_zero] at h
  exact h.congr fun t ↦ by rw [← he t, sub_sub_cancel]

/-- We pass from the integral estimates at real times to the estimates
on increments of the bracket indexed by nonnegative times. -/
theorem bracket_estimates_of_integral_estimates {f : ℝ → ℝ} {B : ℝ≥0 → ℝ}
    (hloc : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t)
    (htail : ∀ᶠ t in atTop, IntegrableOn f (Ioi t))
    (hB : ∀ s t : ℝ≥0, B t - B s = ∫ u in (s : ℝ)..(t : ℝ), f u)
    {τ α : ℝ → ℝ} (hτ : ∀ t, 0 ≤ t → t < τ t)
    (hest : ((fun t ↦ α t ^ 2 - α (τ t) ^ 2) =O[atTop] (fun t ↦ ∫ u in Ioc t (τ t), f u)) ∧
      ((fun t ↦ ∫ u in Ioi t, f u) =O[atTop] (fun t ↦ α t ^ 2))) :
    ∃ L : ℝ, Tendsto B atTop (𝓝 L) ∧
      ((fun t : ℝ≥0 ↦ α t ^ 2 - α ((τ t).toNNReal : ℝ) ^ 2) =O[atTop] (fun t ↦ B (τ t).toNNReal - B t)) ∧
      ((fun t ↦ L - B t) =O[atTop] (fun t ↦ α t ^ 2)) := by
  obtain ⟨L, hL, he, -⟩ := exists_bracket_limit hloc htail hB
  have ht : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  refine ⟨L, hL, ((hest.1.comp_tendsto ht).congr_right ?_).congr_left ?_,
    (hest.2.comp_tendsto ht).congr_left (fun t ↦ (he t).symm)⟩
  · intro t
    have h := (hτ t t.2).le
    rw [hB, Real.coe_toNNReal _ (t.2.trans h), intervalIntegral.integral_of_le h]
    rfl
  · intro t
    rw [Real.coe_toNNReal _ (t.2.trans (hτ t t.2).le)]
    rfl

end NonlinearVRJP
