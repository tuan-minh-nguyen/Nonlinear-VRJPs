/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.JumpPath

/-!
# Stopping a càdlàg path

For Proposition 4.1 (`paper/main.tex`, lines 612–650), we check that a
path stopped at time u is càdlàg and that its jumps agree with those of
the original path through u and vanish afterwards.
-/

public section

open Set Filter Topology
open scoped NNReal

namespace NonlinearVRJP

variable {f : ℝ≥0 → ℝ}

/-- We stop a càdlàg path at time u and keep its value at u afterwards. -/
theorem isCadlag_min_time (hf : IsCadlag f) (u : ℝ≥0) :
    IsCadlag (fun t ↦ f (min t u)) := by
  constructor
  · intro t
    have hc : ContinuousWithinAt (fun s ↦ min s u) (Ioi t) t :=
      (continuous_id.min continuous_const).continuousWithinAt
    have h : Tendsto (fun s ↦ min s u) (𝓝[>] t) (𝓝[≥] min t u) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hc.tendsto, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact min_le_min_right u (show t < s from hs).le
    exact (continuousWithinAt_Ioi_iff_Ici.mp (hf.1 (min t u))).tendsto.comp h
  intro t
  rcases le_or_gt t u with ht | ht
  · obtain ⟨l, hl⟩ := hf.2 t
    refine ⟨l, hl.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    rw [min_eq_left ((show v < t from hv).le.trans ht)]
  · refine ⟨f u, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT ht] with v hv
    rw [min_eq_right hv.1.le]

/-- Stopping preserves the jump at the stopping time itself. After that
time we have zero jump. -/
theorem abs_jumpAt_min_time_le (hf : IsCadlag f) (u t : ℝ≥0) :
    |jumpAt (fun v ↦ f (min v.toNNReal u)) t| ≤ |jumpAt (fun v ↦ f v.toNNReal) t| := by
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with h | h
  · simp [← h, jumpAt_eq_zero_of_nonpos]
  have he : Tendsto (fun v : ℝ ↦ (max v 0).toNNReal) (𝓝[<] (t : ℝ)) (𝓝[<] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc := (continuous_real_toNNReal.comp
        (continuous_id.max (continuous_const (y := (0 : ℝ))))).tendsto (t : ℝ)
      simpa only [Function.comp_def, id_eq, max_eq_left (NNReal.coe_nonneg t),
        Real.toNNReal_coe] using hc.mono_left (nhdsWithin_le_nhds (s := Iio (t : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact (Real.toNNReal_lt_iff_lt_coe (le_max_right _ _)).mpr (max_lt hv h)
  unfold jumpAt
  simp only [max_eq_left (NNReal.coe_nonneg t), Real.toNNReal_coe]
  rcases le_or_gt t u with ht | ht
  · obtain ⟨l, hl⟩ := hf.2 t
    have h₁ : Tendsto (fun v : ℝ ↦ f (max v 0).toNNReal) (𝓝[<] (t : ℝ)) (𝓝 l) :=
      hl.comp he
    have h₂ : Tendsto (fun v : ℝ ↦ f (min (max v 0).toNNReal u))
        (𝓝[<] (t : ℝ)) (𝓝 l) := by
      refine h₁.congr' ?_
      filter_upwards [he.eventually self_mem_nhdsWithin] with v hv
      rw [min_eq_left ((le_of_lt hv).trans ht)]
    rw [leftLim_eq_of_tendsto h₁, leftLim_eq_of_tendsto h₂, min_eq_left ht]
  · have h₂ : Tendsto (fun v : ℝ ↦ f (min (max v 0).toNNReal u))
        (𝓝[<] (t : ℝ)) (𝓝 (f u)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [he.eventually (Ioo_mem_nhdsLT ht)] with v hv
      rw [min_eq_right hv.1.le]
    rw [leftLim_eq_of_tendsto h₂, min_eq_right ht.le, sub_self, abs_zero]
    exact abs_nonneg _

end NonlinearVRJP
