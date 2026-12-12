/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Comparison of tail integrals on successive doubling intervals

For the upper estimate in Proposition 5.7 (paper/main.tex, lines 1455–1492),
we compare two nonnegative functions on each interval from u to 2u. Starting
at t, we add the inequalities up to 2ⁿt and then let n tend to infinity.
-/

public section

open Filter Set MeasureTheory

namespace NonlinearVRJP

/-- A comparison on every doubling interval suffices for integrability and
the same comparison on the whole half-line. -/
theorem integrableOn_and_integral_le_of_doubling {f g : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hf : ∀ x, t ≤ x → IntervalIntegrable f volume t x)
    (hf0 : ∀ u, t ≤ u → 0 ≤ f u) (hg : IntegrableOn g (Ioi t))
    (hg0 : ∀ u, t ≤ u → 0 ≤ g u)
    (hd : ∀ u, t ≤ u → (∫ x in u..(2 * u), f x) ≤ ∫ x in u..(2 * u), g x) :
    IntegrableOn f (Ioi t) ∧ (∫ u in Ioi t, f u) ≤ ∫ u in Ioi t, g u := by
  let r := fun n : ℕ ↦ 2 ^ n * t
  have hr (n : ℕ) : t ≤ r n :=
    le_mul_of_one_le_left ht.le (one_le_pow₀ one_le_two)
  have hlim : Tendsto r atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const ht
  have hf' (n : ℕ) := hf (r n) (hr n)
  have hg' (n : ℕ) : IntervalIntegrable g volume t (r n) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (hr n)).mpr (hg.mono_set Ioc_subset_Ioi_self)
  have hle (n : ℕ) : (∫ x in t..r n, f x) ≤ ∫ x in t..r n, g x := by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [← intervalIntegral.integral_add_adjacent_intervals (hf' n)
        ((hf' n).symm.trans (hf' (n + 1))),
        ← intervalIntegral.integral_add_adjacent_intervals (hg' n)
          ((hg' n).symm.trans (hg' (n + 1)))]
      have hs : r (n + 1) = 2 * r n := by unfold r; rw [pow_succ', mul_assoc]
      rw [hs]
      exact add_le_add ih (hd _ (hr n))
  have hi : IntegrableOn f (Ioi t) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (∫ u in Ioi t, g u) t
      (fun n ↦ (hf' n).1) hlim (Eventually.of_forall fun n ↦ ?_)
    calc
      _ = ∫ x in t..r n, f x := by
        refine intervalIntegral.integral_congr ?_
        rw [uIcc_of_le (hr n)]
        exact fun x hx ↦ (Real.norm_eq_abs _).trans (abs_of_nonneg (hf0 x hx.1))
      _ ≤ ∫ x in t..r n, g x := hle n
      _ ≤ ∫ u in Ioi t, g u := by
        rw [← intervalIntegral.integral_Ioi_sub_Ioi hg (hr n)]
        exact sub_le_self _ (setIntegral_nonneg measurableSet_Ioi
          fun x hx ↦ hg0 x ((hr n).trans (le_of_lt hx)))
  exact ⟨hi, le_of_tendsto_of_tendsto (intervalIntegral_tendsto_integral_Ioi t hi hlim)
    (intervalIntegral_tendsto_integral_Ioi t hg hlim) (Eventually.of_forall hle)⟩

end NonlinearVRJP
