/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.QuantitativeIntegralRescaled
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Second moment of the supremum of a primitive

In Lemma 6.1 of `paper/main.tex`, lines 2205–2228, we take the supremum over the
whole interval. By continuity we can restrict to a countable dense set when proving
measurability.
-/

public section

open TopologicalSpace Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ}

/-- We pass from a pathwise estimate, uniform in time, to a second moment bound. -/
theorem integral_sup_primitive_sq_le {F : Ω → ℝ → ℝ} {B : Ω → ℝ} {A : ℝ}
    (hT : 0 < T) (hB : Integrable (fun ω ↦ B ω ^ 2) P)
    (hm : ∀ t ∈ Icc 0 T, AEMeasurable (fun ω ↦ ∫ s in (0 : ℝ)..t, F ω s) P)
    (hb : ∀ᵐ ω ∂P, IntervalIntegrable (F ω) volume 0 T ∧
      ∀ t ∈ Icc 0 T, |∫ s in (0 : ℝ)..t, F ω s| ≤ A * B ω) :
    let Z := fun ω ↦ ⨆ t : Icc 0 T, |∫ s in (0 : ℝ)..(t : ℝ), F ω s| ^ 2
    Integrable Z P ∧ (∫ ω, Z ω ∂P) ≤ A ^ 2 * ∫ ω, B ω ^ 2 ∂P := by
  intro Z
  have : Nonempty (Icc 0 T) := ⟨⟨0, le_rfl, hT.le⟩⟩
  let d := denseSeq (Icc 0 T)
  let Y := fun ω (t : Icc 0 T) ↦ |∫ s in (0 : ℝ)..(t : ℝ), F ω s| ^ 2
  have hy : ∀ᵐ ω ∂P, ∀ t, Y ω t ≤ A ^ 2 * B ω ^ 2 := by
    filter_upwards [hb] with ω hω t
    rw [← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hω.2 t t.property) _
  have hz : AEMeasurable Z P := by
    have hmd : AEMeasurable (fun ω ↦ ⨆ k, Y ω (d k)) P :=
      AEMeasurable.iSup fun k ↦ ((continuous_id.abs.measurable.comp_aemeasurable (hm _ (d k).property)).pow_const (2 : ℕ))
    refine hmd.congr ?_
    filter_upwards [hb, hy] with ω hω h
    have hcont := intervalIntegral.continuousOn_primitive_interval' hω.1
      (Set.left_mem_uIcc (a := (0 : ℝ)) (b := T))
    rw [Set.uIcc_of_le hT.le] at hcont
    have hc : Continuous (Y ω) := (hcont.abs.pow 2).domRestrict
    have hm1 : BddAbove (range (Y ω)) := ⟨_, forall_mem_range.mpr h⟩
    have hm2 : BddAbove (range fun k ↦ Y ω (d k)) :=
      ⟨_, forall_mem_range.mpr fun _ ↦ h _⟩
    change (⨆ k, Y ω (d k)) = ⨆ t, Y ω t
    refine le_antisymm (ciSup_le fun k ↦ le_ciSup hm1 (d k)) (ciSup_le fun t ↦ ?_)
    by_contra! hlt
    obtain ⟨k, hk⟩ := (denseRange_denseSeq (Icc 0 T)).exists_mem_open
      (isOpen_lt continuous_const hc) ⟨t, hlt⟩
    exact (not_lt_of_ge (le_ciSup hm2 k)) hk
  have hle : Z ≤ᵐ[P] (fun ω ↦ A ^ 2 * B ω ^ 2) := hy.mono fun _ h ↦ ciSup_le h
  have hi := hB.const_mul (A ^ 2)
  have hZ : Integrable Z P := by
    refine hi.mono' hz.aestronglyMeasurable ?_
    filter_upwards [hy, hle] with ω h h'
    have hnn : 0 ≤ Z ω := (sq_nonneg _).trans
      (le_ciSup (f := Y ω) ⟨_, forall_mem_range.mpr h⟩ (Classical.arbitrary _))
    rwa [Real.norm_of_nonneg hnn]
  exact ⟨hZ, (integral_mono_ae hZ hi hle).trans_eq (integral_const_mul _ _)⟩

end NonlinearVRJP
