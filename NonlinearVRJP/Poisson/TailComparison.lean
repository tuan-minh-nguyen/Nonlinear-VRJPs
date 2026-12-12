/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.ReciprocalTail
import Mathlib.Tactic.Linarith

/-!
# Comparison with the tails of reciprocal powers

For conditions (iv) and (v) in Propositions 5.5 and 5.7
(`paper/main.tex`, lines 1231–1283 and 1553–1591), we integrate on
the first interval from t + a to twice that value. The lower scaling
inequality at 1/2 suffices.
-/

public section

open Set Filter Asymptotics MeasureTheory

namespace NonlinearVRJP

variable {w f : ℝ → ℝ} {c a K : ℝ} {p : ℕ}
  (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c)) (hC : ContinuousOn w (Ici c))
  (hint : IntegrableOn (fun u ↦ (w u)⁻¹) (Ici c))
  (hlower : ∀ q > 0, ∃ ε > 0, ∀ᶠ t in atTop, ε ≤ w (q * t) / w t)
  (hp : 1 ≤ p) (hK : 0 < K)

include hw hm hC hint hlower hp hK

/-- A bound by the integrand of the tail suffices for a little-o estimate. -/
theorem isLittleO_reciprocalTail_of_le
    (hf : ∀ᶠ t in atTop, |f t| ≤ K / w (t + a) ^ p) :
    f =o[atTop] (fun t ↦ reciprocalTail w p (t + a)) := by
  obtain ⟨q, hq, hhalf⟩ := hlower (1 / 2) (by norm_num)
  have hs : Tendsto (fun t : ℝ ↦ t + a) atTop atTop :=
    tendsto_atTop_add_const_right atTop a tendsto_id
  have hd := hs.const_mul_atTop (show (0 : ℝ) < 2 by norm_num)
  refine isLittleO_iff.mpr fun ε hε ↦ ?_
  filter_upwards [hf, hs.eventually (eventually_ge_atTop c),
    hd.eventually (eventually_ge_atTop c), hd.eventually hhalf,
    hs.eventually (eventually_ge_atTop (K / (ε * q ^ p)))] with t ht hc hc' hh hb
  have hy := hw _ hc'
  have hh' := (le_div_iff₀ hy).mp hh
  rw [show 1 / 2 * (2 * (t + a)) = t + a by ring] at hh'
  have hlow := le_reciprocalTail_sub hw hm hC hint hp hc
    (show t + a ≤ 2 * (t + a) by
      have h0 : 0 ≤ t + a := (div_pos hK (mul_pos hε (pow_pos hq p))).le.trans hb
      linarith)
  rw [show 2 * (t + a) - (t + a) = t + a by ring] at hlow
  have ht' := (div_le_iff₀ (mul_pos hε (pow_pos hq p))).mp hb
  simp only [Real.norm_eq_abs, abs_of_pos (reciprocalTail_pos hw hm hC hint hp hc)]
  refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (hlow.trans (sub_le_self _ (reciprocalTail_pos hw hm hC hint hp hc').le)) hε.le))
  calc
    _ ≤ K / (q * w (2 * (t + a))) ^ p :=
      div_le_div_of_nonneg_left hK.le (pow_pos (mul_pos hq hy) p)
        (pow_le_pow_left₀ (mul_pos hq hy).le hh' p)
    _ ≤ _ := by
      rw [mul_pow, ← div_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        ((div_le_iff₀ (pow_pos hq p)).mpr (by linarith)) (pow_pos hy p).le

/-- The corresponding estimate for the square root of the tail. -/
theorem isLittleO_sqrt_reciprocalTail_of_sq_le
    (hf : ∀ᶠ t in atTop, f t ^ 2 ≤ K / w (t + a) ^ p) :
    f =o[atTop] (fun t ↦ Real.sqrt (reciprocalTail w p (t + a))) := by
  have hs : Tendsto (fun t : ℝ ↦ t + a) atTop atTop :=
    tendsto_atTop_add_const_right atTop a tendsto_id
  have h := isLittleO_reciprocalTail_of_le (f := fun t ↦ f t ^ 2)
    hw hm hC hint hlower hp hK (a := a)
    (hf.mono fun t ht ↦ by simpa only [abs_of_nonneg (sq_nonneg (f t))] using ht)
  refine isLittleO_iff.mpr fun ε hε ↦ ?_
  filter_upwards [isLittleO_iff.mp h (pow_pos hε 2),
    hs.eventually (eventually_ge_atTop c)] with t ht hc
  have hv := reciprocalTail_pos hw hm hC hint hp hc
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f t)), abs_of_pos hv] at ht
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact le_of_sq_le_sq (by rw [sq_abs, mul_pow, Real.sq_sqrt hv.le]; exact ht)
    (mul_nonneg hε.le (Real.sqrt_nonneg _))

end NonlinearVRJP
