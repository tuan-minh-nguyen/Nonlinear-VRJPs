/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.Cadlag

/-!
# Time rescaling and jumps of a martingale path

In `paper/main.tex`, lines 2264–2288, we compare a rescaled càdlàg path
with a continuous path. We control both the value and the left limit at
each positive time by the same approximation error.
-/

public section

open Set Filter Topology
open scoped NNReal

namespace NonlinearVRJP

/-- We preserve the càdlàg property under a positive time rescaling and
multiplication by any real constant. -/
theorem isCadlag_scaled {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {n : ℝ≥0}
    (hn : 0 < n) (D : ℝ) : IsCadlag (fun t ↦ D * f (n * t)) := by
  have hc : Continuous (fun t : ℝ≥0 ↦ n * t) := continuous_const.mul continuous_id
  have hg : IsCadlag (fun t ↦ f (n * t)) := by
    constructor
    · intro t
      refine Tendsto.comp (hf.1 (n * t)) (f := fun u ↦ n * u) ?_
      refine tendsto_nhdsWithin_iff.mpr ⟨hc.continuousWithinAt, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact mul_lt_mul_of_pos_left hu hn
    · intro t
      obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (n * t)
      refine ⟨l, hl.comp (f := fun u ↦ n * u) ?_⟩
      refine tendsto_nhdsWithin_iff.mpr ⟨hc.continuousWithinAt, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact mul_lt_mul_of_pos_left hu hn
  exact IsCadlag.const.mul hg

/-- At a positive time t the jump is at most twice the uniform distance
to any continuous function on the interval from 0 to t. -/
theorem abs_jump_le_of_continuous_approximation {f z : ℝ≥0 → ℝ}
    (hf : IsCadlag f) (hz : Continuous z) {t : ℝ≥0} (ht : 0 < t)
    {b : ℝ} (he : ∀ u ≤ t, |z u - f u| ≤ b) :
    |f t - Function.leftLim f t| ≤ 2 * b := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have hl : |z t - Function.leftLim f t| ≤ b := by
    have hzt : Tendsto z (𝓝[<] t) (𝓝 (z t)) := hz.continuousWithinAt
    apply le_of_tendsto (hzt.sub (hf.tendsto_nhdsLT_leftLim t)).abs
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact he u (le_of_lt hu)
  rw [two_mul]
  exact (abs_sub_le _ (z t) _).trans (add_le_add ((abs_sub_comm _ _).le.trans (he t le_rfl)) hl)

end NonlinearVRJP
