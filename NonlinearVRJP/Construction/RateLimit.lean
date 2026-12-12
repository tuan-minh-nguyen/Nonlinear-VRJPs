/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Infinitesimal rates from interval estimates

In Proposition 2.1 (`paper/main.tex`, lines 295–310), we divide the
probability bounds by the length of the observation interval and take
the limit from the right.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace NonlinearVRJP

/-- The linear upper and lower bounds determine the first-order coefficient. -/
theorem tendsto_of_interval_bounds {f : ℝ → ℝ≥0∞} {W : ℝ≥0∞} {M : ℝ}
    (hW : W ≠ ∞) (hb : ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      ENNReal.ofReal (h * (1 - 2 * M * h)) * W ≤ f h ∧ f h ≤ ENNReal.ofReal h * W) :
    Tendsto (fun h ↦ (f h).toReal / h) (𝓝[>] 0) (𝓝 W.toReal) := by
  have ht : Tendsto (fun h : ℝ ↦ (1 - 2 * M * h) * W.toReal) (𝓝[>] 0) (𝓝 W.toReal) := by
    have hc : Continuous (fun h : ℝ ↦ (1 - 2 * M * h) * W.toReal) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).mul continuous_const
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with h hh h1
    change 0 < h at hh
    change h < 1 at h1
    obtain ⟨hl, hu⟩ := hb h hh.le h1.le
    have hf : f h ≠ ∞ := (hu.trans_lt (lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW))).ne
    have hle := ENNReal.toReal_mono hf hl
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal'] at hle
    rw [le_div_iff₀' hh, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg).trans hle
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with h hh h1
    change 0 < h at hh
    change h < 1 at h1
    have hu := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW)
      (hb h hh.le h1.le).2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hh.le] at hu
    exact (div_le_iff₀' hh).mpr hu

/-- The probability of a second jump divided by the interval length
vanishes under a quadratic bound. -/
theorem tendsto_zero_of_quadratic {f : ℝ → ℝ≥0∞} {B : ℝ≥0∞} {M : ℝ}
    (hB : B ≠ ∞) (hb : ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      f h ≤ ENNReal.ofReal (2 * M^2 * h^2) * B) :
    Tendsto (fun h ↦ (f h).toReal / h) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun h : ℝ ↦ 2 * M^2 * h * B.toReal) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun h : ℝ ↦ 2 * M^2 * h * B.toReal) :=
      (continuous_const.mul continuous_id).mul continuous_const
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact div_nonneg ENNReal.toReal_nonneg (le_of_lt hh)
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with h hh h1
    change 0 < h at hh
    change h < 1 at h1
    have hu := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB)
      (hb h hh.le h1.le)
    have hp := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg M)) (sq_nonneg h)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp, sq h, ← mul_assoc] at hu
    rw [div_le_iff₀ hh, mul_right_comm _ B.toReal h]
    exact hu

end NonlinearVRJP
