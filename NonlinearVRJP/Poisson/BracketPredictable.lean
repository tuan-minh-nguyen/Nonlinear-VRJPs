/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.BracketPaths
public import NonlinearVRJP.Construction.IncreasingPredictable
public import Mathlib.Probability.Martingale.Basic

/-!
# The predictable version of the bracket

For Proposition 5.1(a) (`paper/main.tex`, lines 882–888), we identify
a predictable version of the compensator in the martingale for the square.
We preserve the martingale property when replacing the compensator
on a single null set.
-/

public section

open MeasureTheory
open scoped NNReal

namespace NonlinearVRJP

/-- In a complete filtration we can choose a predictable compensator
starting at zero with continuous nondecreasing paths. -/
theorem exists_predictable_bracket {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsComplete P] {M A : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) (hMA : Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) ℱ P)
    (hgood : ∀ᵐ ω ∂P, A 0 ω = 0 ∧ Continuous (fun t ↦ A t ω) ∧ Monotone (fun t ↦ A t ω)) :
    ∃ B : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ B ∧
      (∀ᵐ ω ∂P, ∀ t, B t ω = A t ω) ∧
      (∀ ω, B 0 ω = 0 ∧ Continuous (fun t ↦ B t ω) ∧ Monotone (fun t ↦ B t ω)) ∧
      Martingale (fun t ω ↦ M t ω ^ 2 - B t ω) ℱ P := by
  have hs (t) : StronglyMeasurable[ℱ t] (fun ω ↦ M t ω ^ 2) :=
    ((hM.stronglyMeasurable t).measurable.pow_const 2).stronglyMeasurable
  have ha : StronglyAdapted ℱ A := by
    intro t
    have he : A t = fun ω ↦ M t ω ^ 2 - (M t ω ^ 2 - A t ω) :=
      funext fun _ ↦ (sub_sub_cancel _ _).symm
    rw [he]
    exact (hs t).sub (hMA.stronglyMeasurable t)
  obtain ⟨B, hB, he, hpath⟩ := exists_predictable_of_ae_continuous_mono ha hgood
  refine ⟨B, hB, he, hpath, hMA.congr (fun t ↦ (hs t).sub (hB.stronglyAdapted t)) ?_⟩
  intro t
  filter_upwards [he] with ω hω
  exact congrArg (M t ω ^ 2 - ·) (hω t).symm

end NonlinearVRJP
