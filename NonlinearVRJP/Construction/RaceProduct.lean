/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.RaceMinimum

/-!
# The scaled minimum under the product exponential law

For the conditional jump law in Proposition 2.1 (`paper/main.tex`,
lines 276–299), we evaluate the joint law of the strict minimiser and
the holding time under the product measure of the active clocks.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NonlinearVRJP

/-- The probability that clock j rings strictly first and its ringing
time lies in a prescribed Borel set. -/
theorem measure_pi_strict_min {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (j : ι) {B : Set ℝ} (hB : MeasurableSet B) :
    Measure.pi (fun _ : ι ↦ expMeasure 1)
      {x | x j / a j ∈ B ∧ ∀ i, i ≠ j → x j / a j < x i / a i} =
      ENNReal.ofReal (a j / ∑ i, a i) * expMeasure (∑ i, a i) B := by
  classical
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let μ := fun _ : ι ↦ expMeasure 1
  have hind : iIndepFun (fun (i : ι) (x : ι → ℝ) ↦ x i) (Measure.pi μ) :=
    iIndepFun_pi (μ := μ) (X := fun _ ↦ id) (fun _ ↦ measurable_id.aemeasurable)
  have hl (i : ι) : HasLaw (fun x : ι → ℝ ↦ x i) (expMeasure 1) (Measure.pi μ) :=
    (measurePreserving_eval μ i).hasLaw
  have h := measure_race_residual hind hl ha j hB MeasurableSet.univ
  simp only [mem_univ, and_true, measure_univ, mul_one] at h
  refine Eq.trans (congrArg (Measure.pi μ) ?_) h
  ext x
  simp only [mem_ofPred_eq, lt_div_iff₀ (ha _), Subtype.forall, Finset.mem_erase,
    Finset.mem_univ, and_true, mul_comm (a _)]

end NonlinearVRJP
