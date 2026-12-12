/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.ClockLaw

/-!
# Exponential clocks on the completed probability space

For Theorem 1.2(b) (`paper/main.tex`, lines 136–149), we pass to the
completion before working with the martingale filtration of Proposition
4.1 (lines 612–622). We retain the clock array of lines 225–227 and all
almost sure statements about its paths.
-/

public section

open MeasureTheory ProbabilityTheory

namespace NonlinearVRJP

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

instance isProbabilityMeasure_completion [IsProbabilityMeasure P] :
    IsProbabilityMeasure P.completion :=
  ⟨measure_univ (μ := P)⟩

/-- Completion preserves independence and the exponential law of each clock. -/
theorem clock_law_completion {χ : ι → Ω → ℝ} (hind : iIndepFun χ P)
    (hlaw : ∀ i, HasLaw (χ i) (expMeasure 1) P) :
    let Y : ι → NullMeasurableSpace Ω P → ℝ := χ
    iIndepFun Y P.completion ∧ ∀ i, HasLaw (Y i) (expMeasure 1) P.completion := by
  intro Y
  constructor
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
    exact hind
  intro i
  have h : Measurable (Y i) := (hlaw i).aemeasurable.nullMeasurable.measurable'
  refine ⟨h.aemeasurable, ?_⟩
  ext s hs
  rw [Measure.map_apply h hs]
  exact (hlaw i).measure_eq (p := fun x ↦ x ∈ s) hs

end NonlinearVRJP
