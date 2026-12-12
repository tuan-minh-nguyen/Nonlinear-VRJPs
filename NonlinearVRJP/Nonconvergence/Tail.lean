/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.ZeroDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds at integer observation times

For Proposition 4.1 (`paper/main.tex`, lines 612–658), we compare the
remaining quadratic variation to the square of the scale α by summing
the increment bounds along successive iterates of the time change τ.
On a convergent path we also bound the error when we replace R at a
later time by its value at the first observation.
-/

public section

open Asymptotics Topology Set Filter
open scoped NNReal

namespace NonlinearVRJP

variable {M R B σ α : ℝ≥0 → ℝ} {τ : ℝ≥0 → ℝ≥0} {z : ℝ}

private lemma eventually_sq_le_bracket_tail {L c : ℝ}
    (hm : Monotone B) (hL : Tendsto B atTop (𝓝 L)) (hα : Tendsto α atTop (𝓝 0))
    (ht : ∀ t > 0, t < τ t) (ht' : ∀ t > 0, Tendsto (fun n : ℕ ↦ τ^[n] t) atTop atTop)
    (h : ∀ᶠ t in atTop, ‖α t ^ 2 - α (τ t) ^ 2‖ ≤ c * ‖B (τ t) - B t‖) :
    ∀ᶠ t in atTop, α t ^ 2 ≤ c * (L - B t) := by
  obtain ⟨r, hr⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop r, eventually_gt_atTop 0] with t htr ht0
  have htel (j : ℕ) :
      t ≤ τ^[j] t ∧ α t ^ 2 - α (τ^[j] t) ^ 2 ≤ c * (B (τ^[j] t) - B t) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have hj := hr (τ^[j] t) (htr.trans ih.1)
      have hlt := ht (τ^[j] t) (ht0.trans_le ih.1)
      simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hm hlt.le))] at hj
      refine ⟨ih.1.trans hlt.le, ?_⟩
      linarith only [ih.2, (le_abs_self _).trans hj]
  have ha := (hα.comp (ht' t ht0)).pow 2
  have hb := (hL.comp (ht' t ht0)).sub_const (B t)
  have hlim := le_of_tendsto_of_tendsto (ha.const_sub (α t ^ 2)) (hb.const_mul c)
    (Eventually.of_forall (fun j ↦ (htel j).2))
  simpa using hlim

/-- On a path where M + R tends to z, we choose a single integer m
for the two bounds on the bracket. For each δ > 0 we can then take
n sufficiently large and k sufficiently large depending on n. -/
private theorem eventually_observation_bounds_aux (hm : Monotone B) (hr : IsCadlag R)
    (hα : (∀ t, 0 < α t) ∧ Tendsto α atTop (𝓝 0))
    (ht : (∀ t > 0, t < τ t) ∧
      ∀ t > 0, Tendsto (fun n : ℕ ↦ τ^[n] t) atTop atTop)
    (hb : ∃ L : ℝ, Tendsto B atTop (𝓝 L) ∧
      ((fun t ↦ α t ^ 2 - α (τ t) ^ 2) =O[atTop] (fun t ↦ B (τ t) - B t)) ∧
      ((fun t ↦ L - B t) =O[atTop] (fun t ↦ α t ^ 2)))
    (hv : (∀ᶠ t in atTop, BoundedVariationOn R (Ioi t)) ∧
      (fun t ↦ (eVariationOn R (Ioi t)).toReal) =o[atTop] α ∧
      (∀ᶠ t in atTop, σ t ≤ α t ^ 2))
    (hl : Tendsto (fun t ↦ M t + R t - z) atTop (𝓝 0)) :
    ∃ m : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, σ n ≤ α n ^ 2 ∧
      ∀ᶠ k : ℕ in atTop, (1 / ((m : ℝ) + 1)) * α n ^ 2 ≤ B k - B n ∧
        B k - B n < ((m : ℝ) + 1) * α n ^ 2 ∧ |M k + R n - z| ≤ δ * α n := by
  obtain ⟨L, hL, h₁, h₂⟩ := hb
  obtain ⟨c, hc, h₁'⟩ := isBigO_iff'.mp h₁
  obtain ⟨d, _, h₂'⟩ := isBigO_iff'.mp h₂
  have hlo := eventually_sq_le_bracket_tail hm hL hα.2 ht.1 ht.2 h₁'
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ≥0)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨m, hmg⟩ := exists_nat_gt (max c d)
  have hmg' := hmg.trans (lt_add_one (m : ℝ))
  have hmc := (le_max_left c d).trans_lt hmg'
  have hmd := (le_max_right c d).trans_lt hmg'
  refine ⟨m, fun δ hδ ↦ ?_⟩
  filter_upwards [htend.eventually hlo, htend.eventually h₂', htend.eventually hv.1,
    htend.eventually (hv.2.1.bound (half_pos hδ)), htend.eventually hv.2.2]
    with n hnlo hnup hvar hvar' hσ
  have hap := hα.1 n
  have hap2 := pow_pos hap 2
  refine ⟨hσ, ?_⟩
  have hp : 0 < L - B n := pos_of_mul_pos_right (hap2.trans_le hnlo) hc.le
  have hlow : 1 / ((m : ℝ) + 1) * α n ^ 2 < L - B n := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (hc.trans hmc), mul_comm (L - B n)]
    exact hnlo.trans_lt (mul_lt_mul_of_pos_right hmc hp)
  simp only [Real.norm_eq_abs, abs_of_pos hp, abs_of_pos hap2] at hnup
  have hup : L - B n < ((m : ℝ) + 1) * α n ^ 2 :=
    hnup.trans_lt (mul_lt_mul_of_pos_right hmd hap2)
  have htB := (hL.comp htend).sub_const (B n)
  have hlt : Tendsto (fun k : ℕ ↦ |M k + R k - z|) atTop (𝓝 0) := by
    simpa using (hl.comp htend).abs
  filter_upwards [htB.eventually_const_lt hlow, htB.eventually_lt_const hup,
    hlt.eventually_lt_const (mul_pos (half_pos hδ) hap), eventually_gt_atTop n]
    with k hkl hku hk hkn
  refine ⟨hkl.le, hku, ?_⟩
  have hd : |R n - R k| ≤ (eVariationOn R (Ioi (n : ℝ≥0))).toReal := by
    rw [← Real.dist_eq]
    have hcont := (hr.1 (n : ℝ≥0)).tendsto.dist (tendsto_const_nhds (x := R k))
    apply le_of_tendsto hcont
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact hvar.dist_le hu (Nat.cast_lt.mpr hkn)
  simp only [Real.norm_eq_abs, abs_of_pos hap] at hvar'
  rw [show M k + R n - z = (M k + R k - z) + (R n - R k) by ring]
  exact (abs_add_le _ _).trans (by linarith only [hd.trans ((le_abs_self _).trans hvar'), hk])

/-- We absorb the constant in the jump estimate by a positive integer
multiple of the scale. Both constants may depend on the path. -/
theorem eventually_observation_bounds (hm : Monotone B) (hr : IsCadlag R)
    (hα : (∀ t, 0 < α t) ∧ Tendsto α atTop (𝓝 0))
    (ht : (∀ t > 0, t < τ t) ∧
      ∀ t > 0, Tendsto (fun n : ℕ ↦ τ^[n] t) atTop atTop)
    (hb : ∃ L : ℝ, Tendsto B atTop (𝓝 L) ∧
      ((fun t ↦ α t ^ 2 - α (τ t) ^ 2) =O[atTop] (fun t ↦ B (τ t) - B t)) ∧
      ((fun t ↦ L - B t) =O[atTop] (fun t ↦ α t ^ 2)))
    (hv : (∀ᶠ t in atTop, BoundedVariationOn R (Ioi t)) ∧
      (fun t ↦ (eVariationOn R (Ioi t)).toReal) =o[atTop] α ∧
      σ =O[atTop] (fun t ↦ α t ^ 2))
    (hl : Tendsto (fun t ↦ M t + R t - z) atTop (𝓝 0)) :
    ∃ l m : ℕ, let a := fun t ↦ ((l : ℝ) + 1) * α t
              ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, σ n ≤ a n ^ 2 ∧
                ∀ᶠ k : ℕ in atTop, (1 / ((m : ℝ) + 1)) * a n ^ 2 ≤ B k - B n ∧
                  B k - B n < ((m : ℝ) + 1) * a n ^ 2 ∧
                  |M k + R n - z| ≤ δ * a n := by
  obtain ⟨c, _, hσ⟩ := isBigO_iff'.mp hv.2.2
  obtain ⟨l, hlg⟩ := exists_nat_gt c
  let u : ℝ := l + 1
  have hu : 0 < u := by unfold u; positivity
  have hcu : c ≤ u ^ 2 := by unfold u; nlinarith [Nat.cast_nonneg (α := ℝ) l]
  have hsc : ∀ᶠ t in atTop, σ t ≤ (u * α t)^2 := by
    filter_upwards [hσ] with t ht'
    rw [mul_pow]
    simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (α t))] at ht'
    exact ((le_abs_self _).trans ht').trans (mul_le_mul_of_nonneg_right hcu (sq_nonneg _))
  refine ⟨l, eventually_observation_bounds_aux (α := fun t ↦ u * α t) hm hr
    ⟨fun t ↦ mul_pos hu (hα.1 t), by simpa using hα.2.const_mul u⟩ ht ?_
    ⟨hv.1, hv.2.1.const_mul_right hu.ne', hsc⟩ hl⟩
  obtain ⟨L, hL, h₁, h₂⟩ := hb
  refine ⟨L, hL, ?_, ?_⟩
  · simpa only [mul_pow, mul_sub] using h₁.const_mul_left (u ^ 2)
  · simpa only [mul_pow] using h₂.const_mul_right (pow_ne_zero 2 hu.ne')

end NonlinearVRJP
