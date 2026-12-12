/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Ring

/-!
# Bound for an additional jump

For Proposition 2.1 (`paper/main.tex`, lines 295–310), B is the event
of a first jump in an interval of length h and C is the part of B on
which there is exactly one jump. We subtract the estimates on these
events to bound the probability of at least two jumps.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace NonlinearVRJP

/-- The lower bound may be trivial when 2Mh exceeds one. The conclusion
holds for every nonnegative interval length h. -/
theorem measure_two_of_rate_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E B C : Set Ω} {W : ℝ≥0∞} {r M h : ℝ}
    (hC : NullMeasurableSet C P) (hCB : C ⊆ B)
    (hr : 0 ≤ r) (hM : 0 ≤ M) (hh : 0 ≤ h)
    (hw : W ≤ ENNReal.ofReal r * P E)
    (hl : ENNReal.ofReal (h * (1 - 2 * M * h)) * W ≤ P C)
    (hu : P B ≤ ENNReal.ofReal h * W) :
    P (B \ C) ≤ ENNReal.ofReal (2 * M * r * h^2) * P E := by
  have ha : ENNReal.ofReal h ≤
      ENNReal.ofReal (2 * M * h * h) + ENNReal.ofReal (h * (1 - 2 * M * h)) := by
    exact (congrArg ENNReal.ofReal (show h = 2 * M * h * h + h * (1 - 2 * M * h)
      by ring)).le.trans ENNReal.ofReal_add_le
  rw [measure_sdiff hCB hC (measure_ne_top _ _), tsub_le_iff_right]
  refine (hu.trans (mul_le_mul_of_nonneg_right ha (show 0 ≤ W from zero_le))).trans ?_
  rw [add_mul]
  refine add_le_add ((mul_le_mul_of_nonneg_left hw zero_le).trans_eq ?_) hl
  have h2 := mul_nonneg (show (0 : ℝ) ≤ 2 from zero_le_two) hM
  rw [ENNReal.ofReal_mul (mul_nonneg h2 hh), ENNReal.ofReal_mul h2,
    ENNReal.ofReal_mul (mul_nonneg h2 hr), ENNReal.ofReal_mul h2, sq, ENNReal.ofReal_mul hh]
  ring

end NonlinearVRJP
