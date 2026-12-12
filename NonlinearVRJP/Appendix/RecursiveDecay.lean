/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.IsBounded
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Polynomial decay for a perturbed recursive sequence

For Lemma B.4 (`paper/main.tex`, lines 2431–2470), we consider the positive
sequence `(a_k)` and the remainder `(r_k)` in the recursion of the paper.
We assume only that the partial sums of the remainders are bounded above
and that each remainder satisfies the stated pointwise upper bound.

In `isBoundedUnder_rpow_mul_of_recursion_of_bddAbove` we first bound
`a_k` by a constant times `(ν+k)^{-ε}` for some `ε > 0`. We then bound
the sum of the correction terms and prove that `(ν+k)^p a_k` is bounded
above. In `isBoundedUnder_rpow_mul_of_recursion` we treat the special
case of a summable remainder.
-/

public section

open Filter Real Finset

namespace NonlinearVRJP

/-- Harmonic-type lower bound `log((ν+k)/ν) ≤ Σ_{j<k} 1/(ν+j)` for `ν > 0`. -/
theorem log_div_le_sum_inv {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    Real.log ((ν + k) / ν) ≤ ∑ j ∈ range k, 1 / (ν + j) := by
  induction k with
  | zero => simp [hν.ne']
  | succ k ih =>
    rw [sum_range_succ]
    have hk : 0 < ν + k := by positivity
    have hsplit : Real.log ((ν + ((k + 1 : ℕ) : ℝ)) / ν) =
        Real.log ((ν + k) / ν) + Real.log ((ν + k + 1) / (ν + k)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
      ring
    have hstep : Real.log ((ν + k + 1) / (ν + k)) ≤ 1 / (ν + k) := by
      calc Real.log ((ν + k + 1) / (ν + k)) ≤ (ν + k + 1) / (ν + k) - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
        _ = 1 / (ν + k) := by field_simp; ring
    linarith

/-- `exp(-c · Σ_{j<k} 1/(ν+j)) ≤ ((ν+k)/ν)^{-c}` for `c ≥ 0`. -/
theorem exp_neg_mul_sum_inv_le {ν c : ℝ} (hν : 0 < ν) (hc : 0 ≤ c) (k : ℕ) :
    Real.exp (-(c * ∑ j ∈ range k, 1 / (ν + j))) ≤ ((ν + k) / ν) ^ (-c) := by
  have hpos : 0 < (ν + k) / ν := by positivity
  rw [Real.rpow_def_of_pos hpos]
  apply Real.exp_le_exp.mpr
  have := log_div_le_sum_inv hν k
  nlinarith

/-- Lemma B.4 under an upper bound on the partial sums of the remainders. -/
theorem isBoundedUnder_rpow_mul_of_recursion_of_bddAbove {α ν p q : ℝ} (hα : 1 < α) (hν : 0 < ν)
    (hp : 1 < p) (hq : 0 < q) (a r : ℕ → ℝ) (ha : ∀ k, 0 < a k)
    (ha0 : a 0 < q ^ (-1 / (α - 1)))
    (hrec : ∀ k, a (k + 1) ≤ a k * (1 - p / (ν + k) * (1 - q * a k ^ (α - 1)) + r k))
    (hr : BddAbove (Set.range fun k ↦ ∑ j ∈ range k, r j))
    (hr_le : ∀ k, r k ≤ p / (ν + k) * (1 - q * a 0 ^ (α - 1))) :
    IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ (ν + k) ^ p * a k) := by
  have hα1 : 0 < α - 1 := by linarith
  have hp0 : 0 < p := by linarith
  -- `θ = 1 - q a_0^{α-1} > 0`
  have hθ : q * a 0 ^ (α - 1) < 1 := by
    have h1 : a 0 ^ (α - 1) < (q ^ (-1 / (α - 1))) ^ (α - 1) :=
      Real.rpow_lt_rpow (ha 0).le ha0 hα1
    rw [← Real.rpow_mul hq.le, div_mul_cancel₀ _ hα1.ne', Real.rpow_neg_one] at h1
    calc q * a 0 ^ (α - 1) < q * q⁻¹ := mul_lt_mul_of_pos_left h1 hq
      _ = 1 := mul_inv_cancel₀ hq.ne'
  set θ := 1 - q * a 0 ^ (α - 1) with hθ_def
  have hθ_pos : 0 < θ := by linarith
  -- The multiplicative factor `f k`.
  set f : ℕ → ℝ := fun k ↦ 1 - p / (ν + k) * (1 - q * a k ^ (α - 1)) + r k with hf_def
  have hνk : ∀ k : ℕ, 0 < ν + k := fun k ↦ by positivity
  -- Step 1: the sequence is non-increasing, hence bounded by `a 0`.
  have hle0 : ∀ k, a k ≤ a 0 := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hpow : a k ^ (α - 1) ≤ a 0 ^ (α - 1) := Real.rpow_le_rpow (ha k).le ih hα1.le
      have hfac : f k ≤ 1 := by
        have h1 : p / (ν + k) * θ ≤ p / (ν + k) * (1 - q * a k ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left
            (sub_le_sub_left (mul_le_mul_of_nonneg_left hpow hq.le) 1)
            (div_pos hp0 (hνk k)).le
        have := hr_le k
        simp only [hf_def]
        linarith
      calc a (k + 1) ≤ a k * f k := hrec k
        _ ≤ a k * 1 := mul_le_mul_of_nonneg_left hfac (ha k).le
        _ = a k := mul_one _
        _ ≤ a 0 := ih
  -- The factor is positive.
  have hfpos : ∀ k, 0 < f k := by
    intro k
    by_contra h
    have h1 : a k * f k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (ha k).le (le_of_not_gt h)
    linarith [hrec k, ha (k + 1)]
  -- Step 2: `a k ≤ a 0 * exp (Σ_{j<k} (f j - 1))`.
  have hexp : ∀ k, a k ≤ a 0 * Real.exp (∑ j ∈ range k, (f j - 1)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, Real.exp_add]
      have hfe : f k ≤ Real.exp (f k - 1) := by
        linarith [Real.add_one_le_exp (f k - 1)]
      calc a (k + 1) ≤ a k * f k := hrec k
        _ ≤ (a 0 * Real.exp (∑ j ∈ range k, (f j - 1))) * f k :=
            mul_le_mul_of_nonneg_right ih (hfpos k).le
        _ ≤ (a 0 * Real.exp (∑ j ∈ range k, (f j - 1))) * Real.exp (f k - 1) :=
            mul_le_mul_of_nonneg_left hfe
              (mul_nonneg (ha 0).le (Real.exp_pos _).le)
        _ = a 0 * (Real.exp (∑ j ∈ range k, (f j - 1)) * Real.exp (f k - 1)) := by ring
  obtain ⟨R, hR'⟩ := hr
  have hR (k : ℕ) : ∑ j ∈ range k, r j ≤ R := hR' ⟨k, rfl⟩
  -- Step 3: first decay estimate `a k ≤ K₁ ((ν+k)/ν)^{-ε}` with `ε = p θ`.
  set ε := p * θ with hε_def
  have hε : 0 < ε := mul_pos hp0 hθ_pos
  set K₁ := a 0 * Real.exp R with hK₁_def
  have hK₁ : 0 < K₁ := mul_pos (ha 0) (Real.exp_pos R)
  have hdecay1 : ∀ k : ℕ, a k ≤ K₁ * ((ν + k) / ν) ^ (-ε) := by
    intro k
    have hsum : ∑ j ∈ range k, (f j - 1) ≤ -(ε * ∑ j ∈ range k, 1 / (ν + j)) + R := by
      have hterm : ∀ j ∈ range k, f j - 1 ≤ -(ε * (1 / (ν + j))) + r j := by
        intro j _
        have hpow : a j ^ (α - 1) ≤ a 0 ^ (α - 1) :=
          Real.rpow_le_rpow (ha j).le (hle0 j) hα1.le
        have h1 : p / (ν + j) * θ ≤ p / (ν + j) * (1 - q * a j ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left
            (sub_le_sub_left (mul_le_mul_of_nonneg_left hpow hq.le) 1)
            (div_pos hp0 (hνk j)).le
        have h2 : ε * (1 / (ν + j)) = p / (ν + j) * θ := by
          rw [hε_def]; field_simp
        simp only [hf_def]
        linarith
      calc ∑ j ∈ range k, (f j - 1) ≤ ∑ j ∈ range k, (-(ε * (1 / (ν + j))) + r j) :=
            sum_le_sum hterm
        _ = -(ε * ∑ j ∈ range k, 1 / (ν + j)) + ∑ j ∈ range k, r j := by
            rw [sum_add_distrib, sum_neg_distrib, mul_sum]
        _ ≤ -(ε * ∑ j ∈ range k, 1 / (ν + j)) + R := by linarith [hR k]
    calc a k ≤ a 0 * Real.exp (∑ j ∈ range k, (f j - 1)) := hexp k
      _ ≤ a 0 * Real.exp (-(ε * ∑ j ∈ range k, 1 / (ν + j)) + R) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) (ha 0).le
      _ = K₁ * Real.exp (-(ε * ∑ j ∈ range k, 1 / (ν + j))) := by
          rw [Real.exp_add, hK₁_def]; ring
      _ ≤ K₁ * ((ν + k) / ν) ^ (-ε) :=
          mul_le_mul_of_nonneg_left (exp_neg_mul_sum_inv_le hν hε.le k) hK₁.le
  -- Step 4: the correction terms `p q a_j^{α-1} / (ν+j)` are summable.
  set δ := ε * (α - 1) with hδ_def
  have hδ : 0 < δ := mul_pos hε hα1
  set c := p * q * K₁ ^ (α - 1) * ν ^ δ with hc_def
  have hc : 0 ≤ c := by positivity
  have hcorr : ∀ j : ℕ, p * q * a j ^ (α - 1) / (ν + j) ≤ c * (1 / |(j : ℝ) + ν| ^ (1 + δ)) := by
    intro j
    have hνj := hνk j
    have habs : |(j : ℝ) + ν| = ν + j := by rw [abs_of_pos (by linarith)]; ring
    have h1 : a j ^ (α - 1) ≤ (K₁ * ((ν + j) / ν) ^ (-ε)) ^ (α - 1) :=
      Real.rpow_le_rpow (ha j).le (hdecay1 j) hα1.le
    have h2 : (K₁ * ((ν + j) / ν) ^ (-ε)) ^ (α - 1) =
        K₁ ^ (α - 1) * ν ^ δ * (ν + j) ^ (-δ) := by
      rw [Real.mul_rpow hK₁.le (by positivity), ← Real.rpow_mul (by positivity),
        Real.div_rpow hνj.le hν.le, hδ_def]
      rw [show -ε * (α - 1) = -(ε * (α - 1)) by ring, Real.rpow_neg hν.le,
        Real.rpow_neg hνj.le]
      field_simp
    have h3 : (ν + j) ^ (-δ) / (ν + j) = 1 / (ν + j) ^ (1 + δ) := by
      rw [Real.rpow_add hνj, Real.rpow_one, Real.rpow_neg hνj.le]
      field_simp
    rw [habs]
    calc p * q * a j ^ (α - 1) / (ν + j)
        ≤ p * q * (K₁ ^ (α - 1) * ν ^ δ * (ν + j) ^ (-δ)) / (ν + j) := by
          rw [← h2]
          gcongr
      _ = c * ((ν + j) ^ (-δ) / (ν + j)) := by rw [hc_def]; ring
      _ = c * (1 / (ν + j) ^ (1 + δ)) := by rw [h3]
  have hsumm : Summable fun j : ℕ ↦ 1 / |(j : ℝ) + ν| ^ (1 + δ) :=
    (Real.summable_one_div_nat_add_rpow ν (1 + δ)).mpr (by linarith)
  set M := c * ∑' j : ℕ, 1 / |(j : ℝ) + ν| ^ (1 + δ) with hM_def
  -- Step 5: second decay estimate `a k ≤ a 0 e^{M+R} ((ν+k)/ν)^{-p}`.
  have hdecay2 : ∀ k : ℕ, a k ≤ a 0 * Real.exp (M + R) * ((ν + k) / ν) ^ (-p) := by
    intro k
    have hsum : ∑ j ∈ range k, (f j - 1) ≤ -(p * ∑ j ∈ range k, 1 / (ν + j)) + (M + R) := by
      have hterm : ∀ j ∈ range k, f j - 1 ≤
          -(p * (1 / (ν + j))) + c * (1 / |(j : ℝ) + ν| ^ (1 + δ)) + r j := by
        intro j _
        have := hcorr j
        have hνj := hνk j
        have h1 : f j - 1 = -(p * (1 / (ν + j))) + p * q * a j ^ (α - 1) / (ν + j) + r j := by
          simp only [hf_def]; field_simp; ring
        linarith
      have hcs : ∑ j ∈ range k, c * (1 / |(j : ℝ) + ν| ^ (1 + δ)) ≤ M := by
        rw [← mul_sum, hM_def]
        exact mul_le_mul_of_nonneg_left
          (hsumm.sum_le_tsum _ fun j _ ↦ by positivity) hc
      calc ∑ j ∈ range k, (f j - 1)
          ≤ ∑ j ∈ range k,
              (-(p * (1 / (ν + j))) + c * (1 / |(j : ℝ) + ν| ^ (1 + δ)) + r j) :=
            sum_le_sum hterm
        _ = -(p * ∑ j ∈ range k, 1 / (ν + j)) +
              ∑ j ∈ range k, c * (1 / |(j : ℝ) + ν| ^ (1 + δ)) + ∑ j ∈ range k, r j := by
            rw [sum_add_distrib, sum_add_distrib, sum_neg_distrib, mul_sum]
        _ ≤ -(p * ∑ j ∈ range k, 1 / (ν + j)) + (M + R) := by linarith [hR k]
    calc a k ≤ a 0 * Real.exp (∑ j ∈ range k, (f j - 1)) := hexp k
      _ ≤ a 0 * Real.exp (-(p * ∑ j ∈ range k, 1 / (ν + j)) + (M + R)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) (ha 0).le
      _ = a 0 * Real.exp (M + R) * Real.exp (-(p * ∑ j ∈ range k, 1 / (ν + j))) := by
          rw [Real.exp_add]; ring
      _ ≤ a 0 * Real.exp (M + R) * ((ν + k) / ν) ^ (-p) :=
          mul_le_mul_of_nonneg_left (exp_neg_mul_sum_inv_le hν hp0.le k)
            (mul_nonneg (ha 0).le (Real.exp_pos _).le)
  -- Conclusion: `(ν+k)^p a_k ≤ a 0 e^{M+R} ν^p`.
  refine isBoundedUnder_of ⟨a 0 * Real.exp (M + R) * ν ^ p, fun k ↦ ?_⟩
  have hνk' := hνk k
  have hkey : (ν + k) ^ p * ((ν + k) / ν) ^ (-p) = ν ^ p := by
    rw [Real.div_rpow hνk'.le hν.le, Real.rpow_neg hνk'.le, Real.rpow_neg hν.le]
    field_simp
  calc (ν + k) ^ p * a k ≤ (ν + k) ^ p * (a 0 * Real.exp (M + R) * ((ν + k) / ν) ^ (-p)) :=
        mul_le_mul_of_nonneg_left (hdecay2 k) (by positivity)
    _ = a 0 * Real.exp (M + R) * ((ν + k) ^ p * ((ν + k) / ν) ^ (-p)) := by ring
    _ = a 0 * Real.exp (M + R) * ν ^ p := by rw [hkey]

/-- Lemma B.4 for a summable sequence of remainders. -/
theorem isBoundedUnder_rpow_mul_of_recursion {α ν p q : ℝ} (hα : 1 < α) (hν : 0 < ν)
    (hp : 1 < p) (hq : 0 < q) (a r : ℕ → ℝ) (ha : ∀ k, 0 < a k)
    (ha0 : a 0 < q ^ (-1 / (α - 1)))
    (hrec : ∀ k, a (k + 1) ≤ a k * (1 - p / (ν + k) * (1 - q * a k ^ (α - 1)) + r k))
    (hr : Summable r) (hr_le : ∀ k, r k ≤ p / (ν + k) * (1 - q * a 0 ^ (α - 1))) :
    IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ (ν + k) ^ p * a k) := by
  exact isBoundedUnder_rpow_mul_of_recursion_of_bddAbove hα hν hp hq a r ha ha0 hrec
    hr.hasSum.tendsto_sum_nat.bddAbove_range hr_le

end NonlinearVRJP
