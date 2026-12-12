/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.ClockStrongLaw
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform approximation of crossing counts by integrated rates

For the scaling in `paper/main.tex`, lines 153–164, we compare a crossing count `m`
with any integrated rate `H` between its two consecutive clock sums. This includes
times strictly between jumps and does not require a stopping-time argument.
-/

public section

open SimpleGraph MeasureTheory ProbabilityTheory Filter Topology

namespace NonlinearVRJP

/-- Given bounds for the two clock sums around `H`, we estimate the error when we
replace `H` by the number `m` of completed clocks. -/
theorem abs_count_sub_le_of_clock_bounds {S : ℕ → ℝ} {m : ℕ} {H δ b : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) (hb : 0 ≤ b)
    (hl : S m ≤ H) (hu : H ≤ S (m + 1))
    (hm : |S m - m| ≤ δ * m + b)
    (hs : |S (m + 1) - ((m + 1 : ℕ) : ℝ)| ≤ δ * ((m + 1 : ℕ) : ℝ) + b) :
    |(m : ℝ) - H| ≤ 2 * δ * H + 2 * b + 2 := by
  have h₁ := (abs_le.mp hm).1
  have h₂ := (abs_le.mp hs).2
  rw [Nat.cast_add_one] at h₂
  have hm' : (m : ℝ) ≤ 2 * (H + b) := by
    linarith only [h₁, hl, mul_le_mul_of_nonneg_right hδ' (Nat.cast_nonneg m)]
  have hd : δ * m + b ≤ 2 * δ * H + 2 * b := by
    linarith only [mul_le_mul_of_nonneg_left hm' hδ, mul_le_mul_of_nonneg_right hδ' hb]
  rw [abs_le]
  constructor
  · linarith only [hu, h₂, hδ', hd]
  · linarith only [hl, h₁, hd]

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {Ω : Type*} [MeasurableSpace Ω]

/-- On the time interval `[0,nT]` an edge with terminal local time at most `nC` has
integrated rate at most `(nC)^α nT`. Uniformly over this whole range, over all directed
edges and all counts, the error divided by `n * n ^ α` tends to zero in probability. -/
theorem tendsto_measure_clock_count_error [Fintype V] (hconn : G.Connected)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : ℕ → G.Dart → ℕ → Ω → ℝ)
    (hχ_indep : ∀ n, iIndepFun (fun p : G.Dart × ℕ ↦ χ n p.1 p.2) P)
    (hχ_law : ∀ n e k, HasLaw (χ n e k) (expMeasure 1) P)
    {α C T ε : ℝ} (hα : 0 < α) (hC : 0 < C) (hT : 0 < T) (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P {ω | ∃ (e : G.Dart) (m : ℕ) (H : ℝ),
      (∑ k ∈ Finset.range m, χ n e k ω) ≤ H ∧
      H ≤ (∑ k ∈ Finset.range (m + 1), χ n e k ω) ∧
      H ≤ ((n : ℝ) * C) ^ α * (n * T) ∧
      ε * (n * (n : ℝ) ^ α) < |(m : ℝ) - H|}) atTop (𝓝 0) := by
  let D := C ^ α * T
  have hD : 0 < D := mul_pos (Real.rpow_pos_of_pos hC _) hT
  let δ := min (1 / 2 : ℝ) (ε / 4 / D)
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos (by positivity) hD)
  have hδD : δ * D ≤ ε / 4 := (le_div_iff₀ hD).mp (min_le_right _ _)
  let R (n : ℕ) := (n : ℝ) * n ^ α
  have hR : Tendsto R atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
      ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)
  let b (n : ℕ) := ε / 8 * R n
  have hb : Tendsto b atTop atTop := hR.const_mul_atTop (by positivity : 0 < ε / 8)
  have herr := tendsto_measure_clock_sum_error hconn P χ hχ_indep hχ_law δ hδ hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hb.eventually (eventually_ge_atTop 1)] with n hn
  apply measure_mono
  rintro ω ⟨e, m, H, hl, hu, hmax, hbad⟩
  by_contra h
  have hsum (j : ℕ) : |(∑ k ∈ Finset.range j, χ n e k ω) - j| ≤ δ * j + b n :=
    le_of_not_gt fun hgt ↦ h ⟨e, j, hgt⟩
  have hcount := abs_count_sub_le_of_clock_bounds
    (S := fun j ↦ ∑ k ∈ Finset.range j, χ n e k ω) hδ.le (min_le_left _ _)
    (zero_le_one.trans hn) hl hu (hsum m) (hsum (m + 1))
  have hscale : H ≤ D * R n := by
    refine hmax.trans (le_of_eq ?_)
    rw [Real.mul_rpow (Nat.cast_nonneg _) hC.le]
    unfold D R
    ring
  have hrate : δ * H ≤ ε / 4 * R n := by
    refine (mul_le_mul_of_nonneg_left hscale hδ.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hδD
      (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  apply hbad.not_ge
  refine hcount.trans ?_
  change 2 * δ * H + 2 * b n + 2 ≤ ε * R n
  unfold b at hn ⊢
  linarith only [hn, hrate]

end NonlinearVRJP
