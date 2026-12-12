/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Residual exponential clocks at a fixed time

For Lemma B.6 (`paper/main.tex`, lines 2517–2540), we first condition on
the event that every clock exceeds its own deterministic threshold.
We prove the measure identity for all measurable sets of residuals.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NonlinearVRJP

theorem expMeasure_one_shift {x : ℝ} (hx : 0 ≤ x) {B : Set ℝ} (hB : MeasurableSet B) :
    expMeasure 1 {y | x < y ∧ y - x ∈ B} =
      ENNReal.ofReal (Real.exp (-x)) * expMeasure 1 B := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hm : Measurable (fun y : ℝ ↦ y - x) := measurable_id.sub_const x
  have h : ((expMeasure 1).restrict (Ioi x)).map (fun y ↦ y - x) =
      ENNReal.ofReal (Real.exp (-x)) • expMeasure 1 := by
    apply Measure.ext_of_Iic
    intro b
    rw [Measure.map_apply hm measurableSet_Iic,
      Measure.restrict_apply (hm measurableSet_Iic), smul_apply, smul_eq_mul]
    have he : (fun y : ℝ ↦ y - x) ⁻¹' Iic b ∩ Ioi x = Iic (b+x) \ Iic x := by
      ext y
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioi, mem_sdiff, not_le,
        sub_le_iff_le_add]
    rw [he, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
    change (expMeasure 1).real _ = _ * (expMeasure 1).real _
    by_cases hb : 0 ≤ b
    · rw [measureReal_sdiff (Iic_subset_Iic.mpr (le_add_of_nonneg_left hb)) measurableSet_Iic,
        ← cdf_eq_real, ← cdf_eq_real, ← cdf_eq_real]
      simp only [cdf_expMeasure_eq zero_lt_one, ite_eq_left hx, ite_eq_left hb,
        ite_eq_left (add_nonneg hb hx), one_mul, neg_add, Real.exp_add]
      ring
    · rw [sdiff_eq_empty.mpr (Iic_subset_Iic.mpr (add_le_of_nonpos_left (le_of_not_ge hb))),
        measureReal_empty, ← cdf_eq_real, cdf_expMeasure_eq zero_lt_one, ite_eq_right hb, mul_zero]
  have he : {y | x < y ∧ y - x ∈ B} = (fun y ↦ y - x) ⁻¹' B ∩ Ioi x := by
    ext y
    exact and_comm
  rw [he, ← Measure.restrict_apply (hm hB), ← Measure.map_apply hm hB, h,
    smul_apply, smul_eq_mul]

/-- The product law of the residuals, including the probability that all
clocks have survived. -/
theorem expMeasure_pi_shift {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    {B : Set (ι → ℝ)} (hB : MeasurableSet B) :
    Measure.pi (fun _ : ι ↦ expMeasure 1) {y | (∀ i, x i < y i) ∧ (fun i ↦ y i - x i) ∈ B} =
      ENNReal.ofReal (Real.exp (-(∑ i, x i))) * Measure.pi (fun _ : ι ↦ expMeasure 1) B := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let μ := Measure.pi (fun _ : ι ↦ expMeasure 1)
  let S := {y : ι → ℝ | ∀ i, x i < y i}
  let f := fun (y : ι → ℝ) i ↦ y i - x i
  have hm : Measurable f := Measurable.of_eval fun i ↦ (measurable_pi_apply i).sub_const _
  have hc : ENNReal.ofReal (Real.exp (∑ i, x i)) *
      ENNReal.ofReal (Real.exp (-(∑ i, x i))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, ENNReal.ofReal_one]
  have h : μ = ENNReal.ofReal (Real.exp (∑ i, x i)) • (μ.restrict S).map f := by
    apply Measure.pi_eq
    intro s hs
    have hms := MeasurableSet.univ_pi hs
    rw [smul_apply, smul_eq_mul, Measure.map_apply hm hms,
      Measure.restrict_apply (hm hms)]
    have he : f ⁻¹' univ.pi s ∩ S =
        univ.pi (fun i ↦ {y | x i < y ∧ y - x i ∈ s i}) := by
      ext y
      simp only [mem_inter_iff, mem_preimage, mem_univ_pi, mem_ofPred_eq, f, S, forall_and]
      exact and_comm
    rw [he, Measure.pi_pi]
    simp_rw [fun i ↦ expMeasure_one_shift (hx i) (hs i)]
    rw [Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg
      (fun i _ ↦ (Real.exp_pos (-(x i))).le), ← Real.exp_sum,
      Finset.sum_neg_distrib, ← mul_assoc, hc, one_mul]
  have hb := congrArg (fun ν : Measure (ι → ℝ) ↦ ν B) h
  change μ B = (_ • (μ.restrict S).map f : Measure (ι → ℝ)) B at hb
  rw [smul_apply, smul_eq_mul, Measure.map_apply hm hB, Measure.restrict_apply (hm hB)] at hb
  change μ (S ∩ f ⁻¹' B) = _ * μ B
  rw [hb, ← mul_assoc, mul_comm _ (ENNReal.ofReal (Real.exp (∑ i, x i))), hc,
    one_mul, inter_comm]

end NonlinearVRJP
