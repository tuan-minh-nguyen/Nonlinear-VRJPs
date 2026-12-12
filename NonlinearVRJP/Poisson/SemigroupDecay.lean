/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential decay and the integral in Proposition 4.2

In `paper/main.tex`, lines 664–680, we compare the transition matrix with the
projection `P` onto constant functions. If the difference contracts in norm over
each unit interval, we obtain an exponential bound at all positive times.
Integrating the derivative of the exponential, we prove both Poisson identities.
-/

public section

open MeasureTheory NormedSpace Set Filter Topology

namespace NonlinearVRJP.Poisson

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {H P : A}


private theorem continuous_projection_sub_exp (P H : A) :
    Continuous (fun t : ℝ ↦ P - exp (t • H)) :=
  continuous_const.sub <| continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_exp_smul_const H t).continuousAt

/-- A contraction on time intervals of length one suffices for an exponential
estimate on the entire positive half-line. -/
theorem exists_exp_bound_of_transition_contraction [NormedAlgebra ℚ A]
    (hPP : P * P = P) (hPE : ∀ t : ℝ, P * exp (t • H) = P)
    (hEP : ∀ t : ℝ, exp (t • H) * P = P) {m : ℝ} (hm : 0 < m)
    (hc : ‖exp H - m • P‖ ≤ 1 - m) :
    ∃ C > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖P - exp (t • H)‖ ≤ C * Real.exp (-m * t) := by
  let d := fun t : ℝ ↦ P - exp (t • H)
  let g := fun t : ℝ ↦ ‖d t‖ * Real.exp (m * t)
  have hstep (t : ℝ) : d (1 + t) = (exp H - m • P) * d t := by
    have h₁ : exp H * P = P := by simpa only [one_smul] using hEP 1
    unfold d
    rw [add_smul, one_smul, exp_add_of_commute ((Commute.refl H).smul_right t),
      sub_mul, smul_mul_assoc, mul_sub P, hPP, hPE t, sub_self, smul_zero, sub_zero,
      mul_sub, h₁]
  have hgstep (t : ℝ) : g (1 + t) ≤ g t := by
    have hbound := hc.trans (show 1 - m ≤ Real.exp (-m) by linarith [Real.add_one_le_exp (-m)])
    unfold g
    rw [hstep]
    calc
      _ ≤ Real.exp (-m) * ‖d t‖ * Real.exp (m * (1 + t)) :=
        mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))) (Real.exp_pos _).le
      _ = _ := by
        rw [mul_comm (Real.exp (-m)), mul_assoc, ← Real.exp_add]
        ring_nf
  have hgc : Continuous g := (continuous_projection_sub_exp P H).norm.mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hgc.continuousOn (s := Icc 0 1))
  have hiter (k : ℕ) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : g (k + r) ≤ C := by
    induction k with
    | zero =>
      rw [Nat.cast_zero, zero_add]
      exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hC r hr)
    | succ k ih =>
      rw [Nat.cast_succ, add_comm _ (1 : ℝ), add_assoc]
      exact (hgstep _).trans ih
  refine ⟨max C m, hm.trans_le (le_max_right _ _), fun t ht ↦ ?_⟩
  have hr : t - ⌊t⌋₊ ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le ht), sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one t).le⟩
  have h := hiter ⌊t⌋₊ _ hr
  rw [add_sub_cancel] at h
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact h.trans (le_max_left _ _)

/-- We also prove integrability and convergence to the invariant projection. -/
theorem integrableOn_of_transition_contraction [NormedAlgebra ℚ A]
    (hPP : P * P = P) (hPE : ∀ t : ℝ, P * exp (t • H) = P)
    (hEP : ∀ t : ℝ, exp (t • H) * P = P) {m : ℝ} (hm : 0 < m)
    (hc : ‖exp H - m • P‖ ≤ 1 - m) :
    IntegrableOn (fun t : ℝ ↦ P - exp (t • H)) (Ioi 0) ∧
      Tendsto (fun t : ℝ ↦ P - exp (t • H)) atTop (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := exists_exp_bound_of_transition_contraction hPP hPE hEP hm hc
  constructor
  · apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hm) 0).const_mul C).mono'
      (continuous_projection_sub_exp P H).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hC t (le_of_lt ht)
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun t ↦ norm_nonneg _)
      ((eventually_ge_atTop 0).mono hC) ?_
    have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hm))
    simpa only [Function.comp_apply, id_eq, mul_zero] using h.const_mul C

private theorem map_integral_of_transition_derivative (L : A →L[ℝ] A)
    (hi : IntegrableOn (fun t : ℝ ↦ P - exp (t • H)) (Ioi 0))
    (hl : Tendsto (fun t : ℝ ↦ P - exp (t • H)) atTop (𝓝 0))
    (hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ P - exp (s • H)) (L (P - exp (t • H))) t) :
    L (∫ t in Ioi (0 : ℝ), P - exp (t • H)) = 1 - P := by
  rw [← L.integral_comp_comm hi]
  simpa only [zero_smul, exp_zero, zero_sub, neg_sub] using
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hd t) (L.integrable_comp hi) hl

private theorem map_integral_of_transition_zero (L : A →L[ℝ] A)
    (hi : IntegrableOn (fun t : ℝ ↦ P - exp (t • H)) (Ioi 0))
    (hz : ∀ t : ℝ, L (P - exp (t • H)) = 0) :
    L (∫ t in Ioi (0 : ℝ), P - exp (t • H)) = 0 := by
  rw [← L.integral_comp_comm hi]
  simp only [hz, integral_zero]

/-- Under the contraction estimate we derive the two Poisson identities for the
integral in lines 664–680, together with both identities for its invariant mean. -/
theorem poisson_identities_of_transition_contraction [NormedAlgebra ℚ A]
    (hHP : H * P = 0) (hPH : P * H = 0) (hPP : P * P = P)
    (hPE : ∀ t : ℝ, P * exp (t • H) = P) (hEP : ∀ t : ℝ, exp (t • H) * P = P)
    {m : ℝ} (hm : 0 < m) (hc : ‖exp H - m • P‖ ≤ 1 - m) :
    let Q := ∫ t in Ioi (0 : ℝ), P - exp (t • H)
    IntegrableOn (fun t : ℝ ↦ P - exp (t • H)) (Ioi 0) ∧
      H * Q = 1 - P ∧ P * Q = 0 ∧ Q * H = 1 - P ∧ Q * P = 0 := by
  intro Q
  obtain ⟨hi, hl⟩ := integrableOn_of_transition_contraction hPP hPE hEP hm hc
  refine ⟨hi, ?_, ?_, ?_, ?_⟩
  · refine map_integral_of_transition_derivative (ContinuousLinearMap.mul ℝ A H) hi hl ?_
    intro t
    rw [ContinuousLinearMap.mul_apply', mul_sub, hHP, zero_sub]
    exact (hasDerivAt_exp_smul_const' H t).const_sub P
  · refine map_integral_of_transition_zero (ContinuousLinearMap.mul ℝ A P) hi ?_
    intro t
    rw [ContinuousLinearMap.mul_apply', mul_sub, hPP, hPE, sub_self]
  · refine map_integral_of_transition_derivative (ContinuousLinearMap.mul ℝ A |>.flip H) hi hl ?_
    intro t
    change HasDerivAt _ ((P - exp (t • H)) * H) _
    rw [sub_mul, hPH, zero_sub]
    exact (hasDerivAt_exp_smul_const H t).const_sub P
  · refine map_integral_of_transition_zero (ContinuousLinearMap.mul ℝ A |>.flip P) hi ?_
    intro t
    change (P - exp (t • H)) * P = 0
    rw [sub_mul, hPP, hEP, sub_self]

end NonlinearVRJP.Poisson
