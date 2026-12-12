/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.ClockCompletion
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Convergence in law and completion

For Theorem 1.3 and Corollary 1.4 (`paper/main.tex`, lines 153–179) we
construct martingales on the completed probability space. For each sample
path valued in a space with a countably generated Borel σ-algebra, we
recover the same law on the original probability space.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

/-- We transfer the convergence in law back to the original measure.
The limiting random variable can be defined on a different space. -/
theorem tendstoInDistribution_of_completion {E Ω Ω' : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    (X : ℕ → Ω → E) {Z : Ω' → E}
    (h : TendstoInDistribution (fun n (ω : NullMeasurableSpace Ω P) ↦ X n ω)
      atTop Z (fun _ ↦ P.completion) Q) :
    TendstoInDistribution X atTop Z (fun _ ↦ P) Q := by
  have hm (n : ℕ) : AEMeasurable (X n) P :=
    NullMeasurable.aemeasurable (h.forall_aemeasurable n).nullMeasurable.measurable_of_complete
  refine ⟨hm, h.aemeasurable_limit, ?_⟩
  refine h.tendsto.congr' (Eventually.of_forall fun n ↦ ?_)
  apply Subtype.ext
  change P.completion.map (fun ω : NullMeasurableSpace Ω P ↦ X n ω) = P.map (X n)
  ext s hs
  rw [Measure.map_apply_of_aemeasurable (hm n) hs,
    Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hs]
  rfl

end NonlinearVRJP
