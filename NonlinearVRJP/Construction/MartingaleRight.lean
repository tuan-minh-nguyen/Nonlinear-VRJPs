/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Martingales in the right-continuous filtration

For Proposition 4.1 (`paper/main.tex`, lines 595–622), we pass to the
right-continuous filtration without changing the process. For a set
measurable at time s in this filtration, we test the martingale identity
at times u > s and pass to the limit as u decreases to s.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal MeasureTheory.Filtration Topology

namespace NonlinearVRJP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The right continuation of a complete filtration is complete. -/
instance isComplete_rightCont {ι : Type*} [PartialOrder ι] {ℱ : Filtration ι mΩ}
    [ℱ.IsComplete P] : ℱ₊.IsComplete P where
  measurableSet_of_null _ hs t :=
    ℱ.le_rightCont t _ (Filtration.IsComplete.measurableSet_of_null hs t)

/-- A martingale with right-continuous paths and deterministic bounds
on each compact time interval remains a martingale after passing to the
right-continuous filtration. Both path assumptions hold almost surely. -/
theorem martingale_rightCont_of_bounded [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ} (hm : Martingale Z ℱ P)
    (hb : ∀ T : ℝ≥0, ∃ C ≥ 0, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → |Z t ω| ≤ C)
    (hc : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s ↦ Z s ω) (Ici t) t) :
    Martingale Z ℱ₊ P := by
  have ha : StronglyAdapted ℱ₊ Z :=
    fun s ↦ (hm.stronglyMeasurable s).mono (ℱ.le_rightCont s)
  refine ⟨ha, ?_⟩
  intro s t hst
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ₊.le s) (hm.integrable t)
    (fun _ _ _ ↦ (hm.integrable s).integrableOn) ?_ (ha s).aestronglyMeasurable
  intro A hA _
  rcases hst.eq_or_lt with rfl | hst
  · rfl
  obtain ⟨C, -, hC⟩ := hb t
  have hlim : Tendsto (fun u ↦ ∫ ω in A, Z u ω ∂P) (𝓝[>] s) (𝓝 (∫ ω in A, Z s ω ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
      (Eventually.of_forall fun u ↦ (hm.integrable u).aestronglyMeasurable.restrict)
      ?_ (integrable_const _) ?_
    · filter_upwards [Ioc_mem_nhdsGT hst] with u hu
      exact ae_restrict_of_ae (hC.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs]
        exact hω u hu.2)
    · exact ae_restrict_of_ae (hc.mono fun ω hω ↦ (hω s).mono Ioi_subset_Ici_self)
  apply tendsto_nhds_unique hlim
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hst] with u hu
  have hle : ℱ₊ s ≤ ℱ u := by
    rw [ℱ.rightCont_eq]
    exact iInf₂_le_of_le u hu.1 le_rfl
  exact (hm.setIntegral_eq hu.2 (hle A hA)).symm

end NonlinearVRJP
