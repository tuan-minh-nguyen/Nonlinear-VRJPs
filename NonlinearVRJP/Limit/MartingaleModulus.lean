/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Limit.FourthMoment
public import NonlinearVRJP.Limit.Oscillation
public import NonlinearVRJP.Limit.Grid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Modulus of continuity in probability for the rescaled martingales

For tightness in Theorem 1.3 (`paper/main.tex`, lines 2286–2292), we combine the
fourth moment estimate with a maximal inequality on overlapping intervals.
For a fixed threshold, we choose the number of intervals first and then
let the normalising factor tend to infinity.
-/

public section

open MeasureTheory Filter Set Topology
open scoped NNReal

namespace NonlinearVRJP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ≥0} {K ε η : ℝ}

/-- We control the modulus on a grid of m intervals of length d. -/
theorem measureReal_martingale_modulus_le {𝒢 : Filtration ℝ≥0 mΩ}
    {M A : ℝ≥0 → Ω → ℝ} {r : ℝ} {m : ℕ} {d : ℝ≥0}
    (hM : Martingale M 𝒢 P) (hA : Martingale (fun u ω ↦ M u ω ^ 2 - A u ω) 𝒢 P)
    (h₀ : ∀ᵐ ω ∂P, M 0 ω = 0 ∧ A 0 ω = 0)
    (hcad : ∀ᵐ ω ∂P, IsCadlag (fun u ↦ M u ω)) (hK : 0 < K) (hr : 0 < r)
    (hb : ∀ᵐ ω ∂P, ∀ u v : ℝ≥0, u ≤ v → v ≤ T →
      |A v ω - A u ω| ≤ K * ((v : ℝ) - u) ∧
      |M v ω - M u ω| ≤ K / r + K * r * ((v : ℝ) - u))
    (hm : 0 < m) (hd : 0 < d) (hT : T ≤ m * d) (hε : 0 < ε) :
    P.real {ω | ∃ s t : ℝ≥0, s ≤ t ∧ t ≤ T ∧ (t : ℝ) - s ≤ d ∧
      2 * ε < |M t ω - M s ω|} ≤
      m * ((8 * K ^ 2 * (2 * (d : ℝ)) ^ 2 + 12 * (K / r) ^ 2 * K * (2 * d)) / ε ^ 4) := by
  refine measureReal_modulus_le hm hd hT (by positivity) ?_
  intro s t hst ht hlen
  have hbound (u : ℝ≥0) (hu : u ∈ Icc s t) : ∀ᵐ ω ∂P, |M u ω| ≤ K / r + K * r * T := by
    have hut := hu.2.trans ht
    filter_upwards [h₀, hb] with ω he h
    have hmu := (h 0 u zero_le hut).2
    rw [he.1, sub_zero, NNReal.coe_zero, sub_zero] at hmu
    exact hmu.trans (by gcongr)
  refine (le_div_iff₀ (pow_pos hε 4)).mpr
    ((measureReal_exists_lt_abs_sub_pow_four hM hcad hst hbound hε).trans
      ((integral_martingale_increment_fourth_le hM hA h₀ hK hr hb hst ht).trans ?_))
  have hpos := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  gcongr

/-- For each ε and η we choose a positive mesh so that, for all sufficiently large
n, the probability of an increment exceeding ε within this mesh is at most η. -/
theorem exists_martingale_modulus {𝒢 : ℕ → Filtration ℝ≥0 mΩ}
    {M A : ℕ → ℝ≥0 → Ω → ℝ} {r : ℕ → ℝ}
    (hT : 0 < T)
    (hM : ∀ n, Martingale (M n) (𝒢 n) P)
    (hA : ∀ n, Martingale (fun u ω ↦ M n u ω ^ 2 - A n u ω) (𝒢 n) P)
    (h₀ : ∀ n, ∀ᵐ ω ∂P, M n 0 ω = 0 ∧ A n 0 ω = 0)
    (hcad : ∀ n, ∀ᵐ ω ∂P, IsCadlag (fun u ↦ M n u ω))
    (hK : 0 < K) (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop atTop)
    (hb : ∀ n, ∀ᵐ ω ∂P, ∀ u v : ℝ≥0, u ≤ v → v ≤ T →
      |A n v ω - A n u ω| ≤ K * ((v : ℝ) - u) ∧
      |M n v ω - M n u ω| ≤ K / r n + K * r n * ((v : ℝ) - u))
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ d : ℝ≥0, 0 < d ∧ ∀ᶠ n in atTop,
      P.real {ω | ∃ s t : ℝ≥0, s ≤ t ∧ t ≤ T ∧ (t : ℝ) - s ≤ d ∧
        ε < |M n t ω - M n s ω|} ≤ η := by
  let B := 32 * K ^ 2 * (T : ℝ) ^ 2
  have hlim : Tendsto (fun m : ℕ ↦ B / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨m, hm, hsmall⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hlim.eventually (gt_mem_nhds (show 0 < η * (ε / 2) ^ 4 by positivity)))).exists
  let d := T / (m : ℝ≥0)
  have hd : 0 < d := div_pos hT (Nat.cast_pos.mpr hm)
  have he : T ≤ m * d := (mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hm.ne')).symm.le
  have hzero : Tendsto (fun n ↦ K / r n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hrlim
  have hrest : Tendsto (fun n ↦ B / (m : ℝ) + 24 * (K / r n) ^ 2 * K * T)
      atTop (𝓝 (B / (m : ℝ))) := by
    simpa using (tendsto_const_nhds (x := B / (m : ℝ))).add
      ((((hzero.pow 2).const_mul 24).mul_const K).mul_const (T : ℝ))
  refine ⟨d, hd, ?_⟩
  filter_upwards [hrest.eventually (gt_mem_nhds hsmall)] with n hn
  have h := measureReal_martingale_modulus_le (hM n) (hA n) (h₀ n) (hcad n) hK (hr n)
    (hb n) hm hd he (half_pos hε)
  rw [mul_div_cancel₀ ε (two_ne_zero : (2 : ℝ) ≠ 0)] at h
  refine h.trans (le_trans (le_of_eq ?_) ((div_le_iff₀ (pow_pos (half_pos hε) 4)).mpr hn.le))
  dsimp only [B, d]
  push_cast
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr' := hr n
  field_simp
  ring

end NonlinearVRJP
