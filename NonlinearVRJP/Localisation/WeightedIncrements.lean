/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A bound on weighted increments

For the local-time comparison in `paper/main.tex`, lines 1623–1639 and 1657–1667,
we give a discrete estimate. On each interval of indices before the next doubling
of `S`, we sum the increments of `x` with the weight at the start of the interval.
We need an upper bound on `A (k+1)` only when `x` increases at step `k`.
-/

public section

namespace NonlinearVRJP

variable {β C D : ℝ} {S x A : ℕ → ℝ}

private lemma increments_before_doubling (hβ : 1 < β) (hC : 0 < C) (hD : 0 < D)
    (hS : Monotone S) (hSpos : ∀ k, 0 < S k) (hx : Monotone x) (hA₀ : ∀ k, 0 ≤ A k)
    {m n : ℕ} (hmn : m ≤ n)
    (hinc : ∀ k, m ≤ k → k < n → S k ^ β * (x (k+1) - x k) ≤ C * (A (k+1) - A k))
    (hcap : ∀ k, m ≤ k → k < n → x k < x (k+1) → A (k+1) ≤ D * S k)
    (hsmall : ∀ k, m ≤ k → k < n → S k < 2 * S m) :
    x n - x m ≤ C * D * 2 * S m ^ (1 - β) := by
  have hp := hSpos m
  have hprefix (i : ℕ) (hmi : m ≤ i) (hin : i ≤ n) :
      S m ^ β * (x i - x m) ≤ C * A i ∧
      S m ^ β * (x i - x m) ≤ C * (D * (2 * S m)) := by
    induction i, hmi using Nat.le_induction with
    | base =>
      rw [sub_self, mul_zero]
      exact ⟨mul_nonneg hC.le (hA₀ m), by positivity⟩
    | succ k hmk ih =>
      obtain ⟨hfirst, hsecond⟩ := ih (Nat.le_of_succ_le hin)
      have hstep := (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hp.le (hS hmk) (zero_le_one.trans hβ.le))
        (sub_nonneg.mpr (hx (Nat.le_succ k)))).trans (hinc k hmk hin)
      have hsum : S m ^ β * (x (k+1) - x m) ≤ C * A (k+1) := by
        linarith only [hstep, hfirst]
      refine ⟨hsum, ?_⟩
      rcases (hx (Nat.le_succ k)).eq_or_lt with heq | hlt
      · rw [← heq]
        exact hsecond
      · exact hsum.trans (mul_le_mul_of_nonneg_left
          ((hcap k hmk hin hlt).trans (mul_le_mul_of_nonneg_left
            (hsmall k hmk hin).le hD.le)) hC.le)
  rw [Real.rpow_sub hp, Real.rpow_one, ← mul_div_assoc,
    le_div_iff₀ (Real.rpow_pos_of_pos hp β)]
  linarith only [(hprefix n hmn le_rfl).2]

/-- Let `S` be positive and nondecreasing and let `x` be nondecreasing. Suppose
we can bound each increment of `x` weighted by `S k ^ β` by `C` times the
corresponding increment of `A`. At the indices where `x` increases we assume
`A (k+1) ≤ D * S k`. For `β > 1` we obtain a bound uniform in the final index. -/
theorem weighted_increments_le (hβ : 1 < β) (hC : 0 < C) (hD : 0 < D)
    (hS : Monotone S) (hSpos : ∀ k, 0 < S k) (hx : Monotone x) (hA₀ : ∀ k, 0 ≤ A k)
    {m n : ℕ} (hmn : m ≤ n)
    (hinc : ∀ k, m ≤ k → k < n → S k ^ β * (x (k+1) - x k) ≤ C * (A (k+1) - A k))
    (hcap : ∀ k, m ≤ k → k < n → x k < x (k+1) → A (k+1) ≤ D * S k) :
    x n - x m ≤ C * D * (2 / (1 - (2 : ℝ) ^ (1 - β))) * S m ^ (1 - β) := by
  classical
  let q := (2 : ℝ) ^ (1 - β)
  have hq : 0 < 1 - q :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hβ))
  have hp := hSpos m
  have hex : ∃ k, m ≤ k ∧ (2 * S m ≤ S k ∨ k = n) := ⟨n, hmn, Or.inr rfl⟩
  let r := Nat.find hex
  have hrn : r ≤ n := Nat.find_min' hex ⟨hmn, Or.inr rfl⟩
  obtain ⟨hmr, hr⟩ : m ≤ r ∧ (2 * S m ≤ S r ∨ r = n) := Nat.find_spec hex
  have hfront : x r - x m ≤ C * D * 2 * S m ^ (1 - β) :=
    increments_before_doubling hβ hC hD hS hSpos hx hA₀ hmr
      (fun k hmk hkr ↦ hinc k hmk (hkr.trans_le hrn))
      (fun k hmk hkr ↦ hcap k hmk (hkr.trans_le hrn))
      (fun k hmk hkr ↦ lt_of_not_ge fun h ↦ Nat.find_min hex hkr ⟨hmk, Or.inl h⟩)
  have htail : x n - x r ≤ C * D * (2 / (1 - q)) * (q * S m ^ (1 - β)) := by
    rcases hr with hd | heq
    · have hmr' : m < r := hmr.lt_of_ne fun heq ↦ by
        rw [← heq] at hd
        linarith only [hd, hp]
      have hpow : S r ^ (1 - β) ≤ q * S m ^ (1 - β) := by
        rw [show q = (2 : ℝ) ^ (1 - β) from rfl, ← Real.mul_rpow zero_le_two hp.le]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hd (sub_nonpos.mpr hβ.le)
      exact (weighted_increments_le hβ hC hD hS hSpos hx hA₀ hrn
        (fun k hrk ↦ hinc k (hmr.trans hrk))
        (fun k hrk ↦ hcap k (hmr.trans hrk))).trans
          (mul_le_mul_of_nonneg_left hpow (by positivity))
    · rw [heq, sub_self]
      have hqpos : 0 < q := by unfold q; positivity
      positivity
  have hgeom := congrArg (fun a : ℝ ↦ C * D * a * S m ^ (1 - β))
    (div_mul_cancel₀ (2 : ℝ) hq.ne')
  change x n - x m ≤ C * D * (2 / (1 - q)) * S m ^ (1 - β)
  linarith only [hfront, htail, hgeom]
termination_by n - m
decreasing_by omega

end NonlinearVRJP
