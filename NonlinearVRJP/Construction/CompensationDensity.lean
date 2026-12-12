/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Density of a jump time on one holding interval

In the proof of Proposition 5.1(a) (`paper/main.tex`, lines 882–924),
we first write the law of the next jump at a specified neighbour as
a density with respect to time. We then pass from Borel events to
nonnegative measurable functions of the history and the jump time.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NonlinearVRJP

open Classical in
/-- With total rate R, individual rate a and starting time T, the next
jump to the prescribed neighbour has density a exp(−R(u−T)) for u ≥ T. -/
theorem jump_density_of_expMeasure {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (T : ℝ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    ENNReal.ofReal (a / R) * expMeasure R {s | T + s ∈ A} =
    ∫⁻ u : ℝ, if T ≤ u ∧ u ∈ A then
      ENNReal.ofReal a * ENNReal.ofReal (Real.exp (-R * (u - T))) else 0 := by
  let B := {s | T + s ∈ A}
  have hB : MeasurableSet B := (measurable_const.add measurable_id) hA
  change _ * volume.withDensity (exponentialPDF R) B = _
  rw [withDensity_apply _ hB, ← lintegral_indicator hB,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  conv_rhs => rw [← lintegral_add_left_eq_self _ T]
  refine lintegral_congr fun s ↦ ?_
  by_cases hs : 0 ≤ s
  · have hu := le_add_of_nonneg_right (a := T) hs
    by_cases h : T + s ∈ A
    · simp only [indicator_of_mem (show s ∈ B from h), ite_eq_left (And.intro hu h),
        add_sub_cancel_left, exponentialPDF_of_nonneg hs]
      rw [← ENNReal.ofReal_mul (div_pos ha hR).le, ← ENNReal.ofReal_mul ha.le,
        ← mul_assoc, div_mul_cancel₀ _ hR.ne', neg_mul]
    · simp [indicator_of_notMem (show s ∉ B from h), h]
  · have hu : ¬ T ≤ T + s := not_le.mpr (add_lt_of_neg_right _ (lt_of_not_ge hs))
    simp [hu, indicator, exponentialPDF_of_neg (lt_of_not_ge hs)]

open Classical in
/-- Equality of the jump and intensity measures on all Borel events
allows arbitrary nonnegative measurable tests. -/
theorem lintegral_density_of_tests {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {D : Set Ω} (hD : NullMeasurableSet D P)
    {F : Ω → α} (hF : AEMeasurable F P)
    {G : Ω × ℝ → α} (hG : AEMeasurable G (P.prod volume))
    {L : Ω × ℝ → ℝ≥0∞} (hL : AEMeasurable L (P.prod volume))
    (h : ∀ A : Set α, MeasurableSet A → P {ω | ω ∈ D ∧ F ω ∈ A} =
      ∫⁻ ω, ∫⁻ u : ℝ, if G (ω,u) ∈ A then L (ω,u) else 0 ∂volume ∂P)
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, if ω ∈ D then f (F ω) else 0 ∂P) =
      ∫⁻ ω, ∫⁻ u : ℝ, f (G (ω,u)) * L (ω,u) ∂volume ∂P := by
  let Q := P.prod (volume : Measure ℝ)
  have hg := hG.mono_ac (withDensity_absolutelyContinuous Q L)
  have he : (P.restrict D).map F = (Q.withDensity L).map G := by
    ext A hA
    have hs := hG.nullMeasurableSet_preimage hA
    rw [Measure.map_apply_of_aemeasurable hF.restrict hA, Measure.restrict_apply₀' hD,
      inter_comm, Measure.map_apply_of_aemeasurable hg hA, withDensity_apply₀ _ hs,
      ← lintegral_indicator₀ hs, lintegral_prod _ (hL.indicator₀ hs)]
    refine (h A hA).trans ?_
    refine lintegral_congr fun ω ↦ lintegral_congr fun u ↦ ?_
    simp only [indicator, mem_preimage]
  have h1 : (fun ω ↦ if ω ∈ D then f (F ω) else 0) = D.indicator (fun ω ↦ f (F ω)) := by
    ext ω
    simp only [indicator]
  rw [h1, lintegral_indicator₀ hD, ← lintegral_map' hf.aemeasurable hF.restrict, he,
    lintegral_map' hf.aemeasurable hg]
  erw [
    lintegral_withDensity_eq_lintegral_mul₀ hL (hf.comp_aemeasurable hG),
    lintegral_prod _ (hL.mul (hf.comp_aemeasurable hG))]
  refine lintegral_congr fun ω ↦ lintegral_congr fun u ↦ ?_
  exact mul_comm _ _

end NonlinearVRJP
