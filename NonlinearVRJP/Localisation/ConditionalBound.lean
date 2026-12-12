/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# A lower bound for a conditional probability

For the confinement estimate in `paper/main.tex`, lines 393–398 and 454–465,
we test the lower bound against each event of the conditioning σ-algebra.
-/

public section

open MeasureTheory

namespace NonlinearVRJP

/-- If `P(B ∩ A) ≥ p P(B)` for all events `B` of `m`, then almost surely
the conditional probability of `A` given `m` is at least `p`. -/
theorem ae_le_condExp_indicator {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {A : Set Ω} (hA : NullMeasurableSet A P) {p : ℝ}
    (h : ∀ B : Set Ω, MeasurableSet[m] B → p * P.real B ≤ P.real (B ∩ A)) :
    ∀ᵐ ω ∂P, p ≤ (P[A.indicator (fun _ ↦ (1 : ℝ)) | m]) ω := by
  have hI : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const _).indicator₀ hA
  refine ae_of_ae_trim hm ?_
  refine ae_le_of_forall_setIntegral_le (integrable_const p)
    (integrable_condExp.trim hm stronglyMeasurable_condExp) ?_
  intro B hB _
  have hAB : NullMeasurableSet A (P.restrict B) := hA.mono Measure.restrict_le_self
  rw [← setIntegral_trim hm stronglyMeasurable_const hB,
    ← setIntegral_trim hm stronglyMeasurable_condExp hB, setIntegral_condExp hm hI hB,
    integral_indicator₀ hAB, Measure.restrict_restrict₀ hAB, Set.inter_comm A B,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  exact h B hB

end NonlinearVRJP
