/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds for a single jump in a short time interval

For Proposition 2.1 (`paper/main.tex`, lines 295–310), we bound the
probability of a jump to a given neighbour of rate r when the total
rate is R. In the lower bound we include survival after the jump under
an upper bound M on the exit rate.
-/

public section

namespace NonlinearVRJP

/-- The lower and upper estimates differ by at most 2rMh². -/
theorem jump_rate_bounds {r R M h : ℝ} (hr : 0 < r) (hR : 0 < R) (hM : R ≤ M)
    (hh : 0 ≤ h) :
    (r * h * (1 - 2 * M * h) ≤ Real.exp (-M * h) * (r / R * (1 - Real.exp (-R * h)))) ∧
    (r / R * (1 - Real.exp (-R * h)) ≤ r * h) := by
  have he : R * h * Real.exp (-R * h) ≤ 1 - Real.exp (-R * h) := by
    have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (R * h)) (Real.exp_pos (-R * h)).le
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero] at h₁
    rw [neg_mul]
    linarith
  have hid : r / R * (R * h) = r * h := by rw [← mul_assoc, div_mul_cancel₀ _ hR.ne']
  have hpos := (div_pos hr hR).le
  constructor
  · calc
      _ ≤ r * h * Real.exp (-M * h + -R * h) := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (Real.add_one_le_exp _)) (mul_nonneg hr.le hh)
        linarith [mul_le_mul_of_nonneg_right hM hh]
      _ = Real.exp (-M * h) * (r / R * (R * h * Real.exp (-R * h))) := by
        rw [Real.exp_add, ← mul_assoc (r / R), hid]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hpos) (Real.exp_pos _).le
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hpos) hid.le
    linarith [Real.add_one_le_exp (-R * h)]

end NonlinearVRJP
