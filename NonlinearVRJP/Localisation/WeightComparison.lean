/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The scaling inequality for local time ratios

For Proposition 5.9 (`paper/main.tex`, lines 1623–1732), let `x` be the
current local time at a vertex and `y` the sum of local times at its neighbours.
Until the first local time doubles, we compare the weight at `2x` with the
weight at a neighbour whose local time is at least the neighbourhood average.
-/

public section

open Filter Topology

namespace NonlinearVRJP

variable {β C r d c : ℝ} {w : ℝ → ℝ}

/-- The first scaling condition of Theorem 1.2(b) bounds the ratio of weights
in terms of a power of the reciprocal of the neighbourhood sum. -/
theorem weight_comparison_of_small_ratio (hβ : 1 < β) (hC : 0 < C)
    (hd : 0 < d) (hw : ∀ t, c ≤ t → 0 < w t)
    (hscale : ∀ t, c ≤ t → ∀ q : ℝ, 0 < q → q ≤ r → c ≤ q * t →
      w (q * t) ≤ C * q ^ β * w t)
    {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hcx : c ≤ x) (hcz : c ≤ z) (hlarge : y ≤ d * z)
    (hsmall : 2 * d * x ≤ r * y) :
    y ^ β ≤ C * (2 * d * x) ^ β / w (2 * x) * w z := by
  have hwz := hw z hcz
  have hwx := hw (2 * x) (by linarith)
  have hp : 0 < 2 * x / z := by positivity
  have hratio : 2 * x / z ≤ 2 * d * x / y := by
    rw [div_le_div_iff₀ hz hy]
    linarith only [mul_le_mul_of_nonneg_left hlarge (show 0 ≤ 2 * x by positivity)]
  have h := hscale z hcz (2 * x / z) hp (hratio.trans ((div_le_iff₀ hy).mpr hsmall))
    (by rw [div_mul_cancel₀ _ hz.ne']; linarith)
  rw [div_mul_cancel₀ _ hz.ne'] at h
  have hr := Real.rpow_le_rpow hp.le hratio (by linarith : 0 ≤ β)
  have hle := h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hC.le) hwz.le)
  rw [Real.div_rpow (by positivity) hy.le, ← mul_div_assoc, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)] at hle
  rw [div_mul_eq_mul_div, le_div_iff₀ hwx, mul_comm]
  exact hle

/-- We choose a deterministic lower bound on the ratio. For any smaller ratio,
the sum of the possible increments before doubling is strictly less than `x`. -/
theorem exists_small_ratio_bound (hβ : 1 < β) (hC : 0 < C) (hr : 0 < r) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y u : ℝ, 0 < x → 0 < y → 0 < u → x < ε * y →
      2 * d * x ≤ r * y ∧
      C * (2 * d * x) ^ β / u * (8 * u) * (2 / (1 - (2 : ℝ) ^ (1 - β))) *
        y ^ (1 - β) < x := by
  let H := C * (2 * d) ^ β * 8 * (2 / (1 - (2 : ℝ) ^ (1 - β)))
  have hp : 0 < β - 1 := sub_pos.mpr hβ
  have hcont : Continuous (fun t : ℝ ↦ H * t ^ (β - 1)) :=
    continuous_const.mul (Real.continuous_rpow_const hp.le)
  have hh : ∀ᶠ t : ℝ in 𝓝 0, H * t ^ (β - 1) < 1 := by
    apply hcont.continuousAt.eventually (gt_mem_nhds _)
    simp [Real.zero_rpow hp.ne']
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨min δ (r / (2 * d)), by positivity, ?_⟩
  intro x y u hx hy hu hxy
  have hratio := (div_lt_iff₀ hy).mpr hxy
  refine ⟨?_, ?_⟩
  · have hl := (div_lt_div_iff₀ hy (show 0 < 2 * d by positivity)).mp
      (hratio.trans_le (min_le_right _ _))
    linarith
  · have hs := h (y := x / y) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hx hy)]
      exact hratio.trans_le (min_le_left _ _))
    have heq : C * (2 * d * x) ^ β / u * (8 * u) * (2 / (1 - (2 : ℝ) ^ (1 - β))) *
        y ^ (1 - β) = H * (x / y) ^ (β - 1) * x := by
      unfold H
      rw [Real.mul_rpow (by positivity) hx.le, Real.div_rpow hx.le hy.le,
        Real.rpow_sub_one hx.ne', Real.rpow_sub_one hy.ne', Real.rpow_sub hy, Real.rpow_one]
      field_simp
    exact heq.trans_lt ((mul_lt_mul_of_pos_right hs hx).trans_eq (one_mul _))

end NonlinearVRJP
