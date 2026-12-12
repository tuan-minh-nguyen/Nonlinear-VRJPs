/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.OccupationAverage
public import NonlinearVRJP.Analysis.RescaledOccupation
public import NonlinearVRJP.Analysis.MixedBracket
public import NonlinearVRJP.Provider.LocalTimeLLN

/-!
# Convergence of the integrated quadratic covariation rates

For Theorem 1.3 (`paper/main.tex`, lines 2266–2286), we start with the
time integral on the right of line 2268. We prove its uniform convergence
in probability to the integral involving the three effective resistances.
The argument uses the law of large numbers and continuity along the ODE.
We identify the predictable quadratic covariation of the
two martingales in `FluctuationBracket.lean`.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

variable {V Ω : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
  {G : SimpleGraph V} [G.LocallyFinite] {ϑ : V → ℝ} {α T : ℝ} {y : ℝ → V → ℝ}
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (hconn : G.Connected) (hϑ : ∀ v, 0 < ϑ v) (hα : 1 < α) (ρ : V)
  (hy : Provider.IsOdeSolution ϑ α y) (χ : ℕ → G.Dart → ℕ → Ω → ℝ)
  (hind : ∀ n, iIndepFun (fun q : G.Dart × ℕ ↦ χ n q.1 q.2) P)
  (hlaw : ∀ n e k, HasLaw (χ n e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "Y" => (fun n ω e k ↦ χ n e k ω)
local notation "w" => (fun u : ℝ ↦ u ^ α)
local notation "ℓ" => (fun (n : ℕ) (v : V) ↦ (n : ℝ) * ϑ v)
local notation "x" => (fun (n : ℕ) ω (t : ℝ) v ↦ localTime g w (ℓ n) ρ (Y n ω) v (n * t) / n)
local notation "X" => (fun (n : ℕ) ω (t : ℝ) ↦ position g w (ℓ n) ρ (Y n ω) (n * t))

include hϑ hα hy hind hlaw

/-- The additive functional of any continuous observable converges to
the time integral of its average along y. -/
theorem tendsto_measure_occupation_average (hT : 0 < T) (f : V → (V → ℝ) → ℝ)
    (hf : ∀ k z, (∀ v, 0 < z v) → ContinuousAt (f k) z) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P {ω | ∃ t ∈ Icc 0 T, ε <
      |(∫ s in (0 : ℝ)..t, f (X n ω s) (x n ω s)) -
        ∫ s in (0 : ℝ)..t, ∑ k, (y s k ^ α / ∑ v, y s v ^ α) * f k (y s)|})
      atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hb⟩ := exists_delta_occupation_average hϑ hy hT f hf he
  have hlln := Provider.tendsto_rescaled_localTime hconn ϑ hϑ α hα ρ y hy.1 hy.2 P χ hind hlaw
    T hT δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlln
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  apply measure_mono_ae
  filter_upwards [ae_clock_regular hconn P (χ n) (hind n) (hlaw n)] with ω hω
  rintro ⟨t, ht, ht'⟩
  by_contra h
  apply ht'.not_ge
  apply hb (x n ω) (X n ω) _ _ t ht
  · intro s hs
    rw [pi_norm_le_iff_of_nonneg hδ.le]
    intro v
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact le_of_not_gt fun hv ↦ h ⟨v, s, hs, hv⟩
  · exact fun i ↦ rescaled_occupation hconn hϑ hα ρ hω.1 hω.2 (Nat.cast_pos.mpr hn)
      hT i (hf i)

/-- The right-hand side in line 2268 converges uniformly in probability
to the covariance integral in line 2286 for every pair of vertices. -/
theorem tendsto_measure_integral_mixedBracket [DecidableRel G.Adj] (i j : V)
    (hT : 0 < T) {ε : ℝ} (he : 0 < ε) :
    let R := fun s ↦ effectiveResistance G (fun v ↦ y s v ^ α)
    Tendsto (fun n : ℕ ↦ P {ω | ∃ t ∈ Icc 0 T, ε <
      |(∫ s in (0 : ℝ)..t, mixedBracket G α i j ρ (X n ω s) (x n ω s)) -
        ∫ s in (0 : ℝ)..t, (R s i ρ + R s j ρ - R s i j) / ∑ v, y s v ^ α|})
      atTop (𝓝 0) := by
  intro R
  have hi (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ s in (0 : ℝ)..t, (R s i ρ + R s j ρ - R s i j) / ∑ v, y s v ^ α) =
      ∫ s in (0 : ℝ)..t, ∑ k, (y s k ^ α / ∑ v, y s v ^ α) *
        mixedBracket G α i j ρ k (y s) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun s hs ↦ (average_mixedBracket hconn α i j ρ (y s)
      (fun v ↦ (hϑ v).trans_le (hy.ge hϑ s hs.1 v))).symm
  have hlim := tendsto_measure_occupation_average hconn hϑ hα ρ hy χ hind hlaw hT
    (mixedBracket G α i j ρ) (continuousAt_mixedBracket hconn α i j ρ) he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun n ↦ measure_mono ?_)
  rintro ω ⟨t, ht, h⟩
  rw [hi t ht] at h
  exact ⟨t, ht, h⟩

end NonlinearVRJP
