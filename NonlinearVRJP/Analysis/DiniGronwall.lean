/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.Compact

/-!
# A Grönwall inequality for right lower Dini derivatives

Source: `paper/main.tex`, proof of Proposition 3.3, lines 516–531.

Let `R : [0, ∞) → [0, ∞)` be non-increasing and right-continuous, and suppose that
`liminf_{h ↓ 0} (R(t) − R(t + h)) / h ≥ c R(t)` for every `t ≥ 0`, with `c ≥ 0`
(this is (sub.dR), line 517). Then `R(t) ≤ e^{−ct} R(0)`. Following the paper, one shows
that `G(t) = e^{ct} R(t)` is non-increasing: `G` is lower semicontinuous, and a strict
increase `G(s) < G(t)` would produce an interior minimum of `G(u) − εu` on `[s, t]` that
contradicts the slope bound.

The hypothesis `liminf ≥ c R(t)` is encoded as
`∀ ε > 0, ∀ᶠ h in 𝓝[>] 0, c R(t) − ε ≤ (R(t) − R(t + h)) / h`, which allows the liminf to
be `+∞` (deviation D5 discusses why the real `liminf` is avoided).

## Main statement

* `NonlinearVRJP.le_exp_neg_mul_of_liminf_slope`
-/

public section

open Filter Topology Set

namespace NonlinearVRJP

/-- **Grönwall inequality for right Dini derivatives** (proof of Proposition 3.3,
paper lines 516–531). -/
theorem le_exp_neg_mul_of_liminf_slope {R : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hR0 : ∀ t, 0 ≤ t → 0 ≤ R t) (hanti : AntitoneOn R (Ici 0))
    (hright : ∀ t, 0 ≤ t → ContinuousWithinAt R (Ici t) t)
    (hslope : ∀ t, 0 ≤ t → ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ),
      c * R t - ε ≤ (R t - R (t + h)) / h) :
    ∀ t, 0 ≤ t → R t ≤ Real.exp (-(c * t)) * R 0 := by
  set G : ℝ → ℝ := fun u ↦ Real.exp (c * u) * R u with hG
  -- Main claim: `G` is non-increasing on `[0, ∞)`.
  have hmain : ∀ s t, 0 ≤ s → s < t → G t ≤ G s := by
    intro s t hs hst
    by_contra hlt
    push Not at hlt
    set ε := (G t - G s) / (2 * (t - s)) with hε_def
    have hε : 0 < ε := div_pos (by linarith) (by linarith)
    set F : ℝ → ℝ := fun u ↦ G u - ε * u with hF
    have hFst : F s < F t := by
      simp only [hF]
      have : ε * (t - s) = (G t - G s) / 2 := by
        rw [hε_def]; field_simp
      nlinarith
    -- `F` is lower semicontinuous on `[s, t]`.
    have hlsc : LowerSemicontinuousOn F (Icc s t) := by
      intro x hx y hy
      have hx0 : 0 ≤ x := hs.trans hx.1
      -- right part: continuity from the right
      have hFr : ContinuousWithinAt F (Ici x) x := by
        have h1 : ContinuousWithinAt (fun u ↦ Real.exp (c * u)) (Ici x) x :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt
        exact (h1.mul (hright x hx0)).sub
          (continuous_const.mul continuous_id).continuousWithinAt
      have hright_ev : ∀ᶠ x' in 𝓝 x, x' ∈ Ici x → y < F x' :=
        eventually_nhdsWithin_iff.mp (hFr.eventually (lt_mem_nhds hy))
      -- left part: comparison with `φ(x') = e^{c x'} R(x) − ε x'`
      have hφ : Continuous fun u : ℝ ↦ Real.exp (c * u) * R x - ε * u := by fun_prop
      have hleft_ev : ∀ᶠ x' in 𝓝 x, y < Real.exp (c * x') * R x - ε * x' :=
        hφ.continuousAt.eventually (lt_mem_nhds (by simpa [hF, hG] using hy))
      refine eventually_nhdsWithin_iff.mpr ?_
      filter_upwards [hright_ev, hleft_ev] with x' hr hl hx'
      rcases le_total x x' with h | h
      · exact hr h
      · have hx'0 : 0 ≤ x' := hs.trans hx'.1
        have hRle : R x ≤ R x' := hanti hx'0 hx0 h
        have : Real.exp (c * x') * R x ≤ Real.exp (c * x') * R x' :=
          mul_le_mul_of_nonneg_left hRle (Real.exp_pos _).le
        simp only [hF, hG]
        linarith
    -- A minimum of `F` on `[s, t]`, attained before `t`.
    obtain ⟨u₀, hu₀, hmin⟩ := hlsc.exists_isMinOn (nonempty_Icc.mpr hst.le) isCompact_Icc
    have hu₀t : u₀ < t := by
      rcases lt_or_eq_of_le hu₀.2 with h | h
      · exact h
      · exfalso
        have := hmin (left_mem_Icc.mpr hst.le)
        rw [h] at this
        exact absurd this (not_le.mpr hFst)
    have hu₀0 : 0 ≤ u₀ := hs.trans hu₀.1
    -- Slope bound at `u₀` with a small tolerance.
    set ε' := ε / (2 * Real.exp (c * u₀) * Real.exp c) with hε'_def
    have hε' : 0 < ε' := by positivity
    have hev := hslope u₀ hu₀0 ε' hε'
    have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < min 1 (t - u₀) :=
      nhdsWithin_le_nhds (gt_mem_nhds (lt_min one_pos (by linarith)))
    have hpos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
    obtain ⟨h, hh, hhs, hh0⟩ := (hev.and (hsmall.and hpos)).exists
    have hh1 : h < 1 := lt_of_lt_of_le hhs (min_le_left _ _)
    have hht : u₀ + h ≤ t := by linarith [min_le_right 1 (t - u₀)]
    -- From the minimum: `G(u₀+h) − G(u₀) ≥ ε h`.
    have hge : ε * h ≤ G (u₀ + h) - G u₀ := by
      have := hmin ⟨by linarith [hu₀.1], hht⟩
      simp only [hF, Set.mem_ofPred_eq] at this
      linarith [mul_add ε u₀ h]
    -- From the slope bound: `G(u₀+h) − G(u₀) ≤ ε h / 2`.
    have hRh : R (u₀ + h) ≤ R u₀ - h * (c * R u₀ - ε') := by
      rw [le_div_iff₀ hh0, mul_comm _ h] at hh
      linarith
    have hexp1 : Real.exp (c * h) * (1 - c * h) ≤ 1 := by
      have := Real.add_one_le_exp (-(c * h))
      calc Real.exp (c * h) * (1 - c * h) ≤ Real.exp (c * h) * Real.exp (-(c * h)) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hexpc : Real.exp (c * h) ≤ Real.exp c :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hle : G (u₀ + h) - G u₀ ≤ ε * h / 2 := by
      have hA : 0 < Real.exp (c * u₀) := Real.exp_pos _
      have hsplit : Real.exp (c * (u₀ + h)) = Real.exp (c * u₀) * Real.exp (c * h) := by
        rw [← Real.exp_add]; ring_nf
      have h1 : G (u₀ + h) ≤ Real.exp (c * u₀) * Real.exp (c * h) *
          (R u₀ * (1 - c * h) + h * ε') := by
        simp only [hG]
        rw [hsplit]
        have := mul_le_mul_of_nonneg_left hRh (mul_pos hA (Real.exp_pos (c * h))).le
        linarith
      have h2 : Real.exp (c * u₀) * Real.exp (c * h) * (R u₀ * (1 - c * h)) ≤
          Real.exp (c * u₀) * R u₀ := by
        have := mul_le_mul_of_nonneg_left hexp1 (mul_nonneg hA.le (hR0 u₀ hu₀0))
        nlinarith
      have h3 : Real.exp (c * u₀) * Real.exp (c * h) * (h * ε') ≤ ε * h / 2 := by
        have hε'eq : Real.exp (c * u₀) * Real.exp c * ε' = ε / 2 := by
          rw [hε'_def]; field_simp
        calc Real.exp (c * u₀) * Real.exp (c * h) * (h * ε')
            ≤ Real.exp (c * u₀) * Real.exp c * (h * ε') := by
              gcongr
          _ = h * (Real.exp (c * u₀) * Real.exp c * ε') := by ring
          _ = ε * h / 2 := by rw [hε'eq]; ring
      simp only [hG] at h1 ⊢
      nlinarith
    nlinarith
  intro t ht
  rcases eq_or_lt_of_le ht with h0 | hpos
  · subst h0; simp
  · have hGt := hmain 0 t le_rfl hpos
    simp only [hG, mul_zero, Real.exp_zero, one_mul] at hGt
    have hA : 0 < Real.exp (c * t) := Real.exp_pos _
    calc R t = Real.exp (-(c * t)) * (Real.exp (c * t) * R t) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (-(c * t)) * R 0 :=
          mul_le_mul_of_nonneg_left hGt (Real.exp_pos _).le

end NonlinearVRJP
