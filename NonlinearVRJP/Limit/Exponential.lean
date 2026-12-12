/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Taylor estimate for the martingale characteristic function

In Theorem 1.3 (`paper/main.tex`, lines 2286–2292), we estimate the exponential
of a martingale increment multiplied by the exponential of half its bracket
increment. We retain the terms of order two in the martingale increment and
of order one in the bracket increment.
-/

public section

namespace NonlinearVRJP

/-- For a martingale increment `x` and a bracket increment `a`, we bound the
remainder by a multiple of the sum of their respective second and first powers
in absolute value. -/
theorem norm_exp_bracket_sub_le {x a δ : ℝ} (hx : |x| ≤ δ) (ha : |a| ≤ δ)
    (hd : δ ≤ 1 / 2) :
    ‖Complex.exp ((x : ℂ) * Complex.I + (a : ℂ) / 2) -
      (1 + ((x : ℂ) * Complex.I + ((a : ℂ) - (x : ℂ) ^ 2) / 2))‖ ≤
        100 * δ * (x ^ 2 + |a|) := by
  let z := (x : ℂ) * Complex.I + (a : ℂ) / 2
  have hxI : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  have hz : ‖z‖ ≤ |x| + |a| / 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [hxI, Complex.norm_div]
    norm_num
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hx
  have hzδ : ‖z‖ ≤ 2 * δ := by linarith
  have hz₂ : ‖z‖ ^ 2 ≤ 2 * (x ^ 2 + |a|) := by
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) hz 2
    have h₂ := mul_le_mul_of_nonneg_left (ha.trans hd) (abs_nonneg a)
    linarith only [h₁, h₂, sq_nonneg (|x| - |a| / 2), sq_abs x, abs_nonneg a]
  have h₃ : ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ 4 * δ * (x ^ 2 + |a|) := by
    have hb := Complex.exp_bound (x := z) (by linarith) (n := 3) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    have hz₃ := mul_le_mul hz₂ hzδ (norm_nonneg _) (by positivity)
    linarith only [hb, hz₃, pow_nonneg (norm_nonneg z) 3]
  have h₄ : ‖(a : ℂ) / 4 * (z + (x : ℂ) * Complex.I)‖ ≤ δ * |a| := by
    rw [Complex.norm_mul, Complex.norm_div]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
    rw [hxI]
    norm_num
    linarith only [mul_nonneg hδ (abs_nonneg a), mul_le_mul_of_nonneg_left hzδ (abs_nonneg a),
      mul_le_mul_of_nonneg_left hx (abs_nonneg a)]
  have heq : Complex.exp z - (1 + ((x : ℂ) * Complex.I + ((a : ℂ) - (x : ℂ) ^ 2) / 2)) =
      (Complex.exp z - (1 + z + z ^ 2 / 2)) + (a : ℂ) / 4 * (z + (x : ℂ) * Complex.I) := by
    rw [show (x : ℂ) ^ 2 = -((x : ℂ) * Complex.I) ^ 2 by
      rw [mul_pow, Complex.I_sq]; ring]
    dsimp [z]
    ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  linarith only [h₃, h₄, mul_nonneg hδ (sq_nonneg x), mul_nonneg hδ (abs_nonneg a)]

end NonlinearVRJP
