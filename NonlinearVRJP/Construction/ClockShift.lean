/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.RaceShift
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Translating one clock in a countable family

For the conditional clock law in Proposition 2.1 (`paper/main.tex`,
lines 271–310), we subtract a fixed amount from one clock on the event
that this clock exceeds that amount. We compare the laws on all events
measurable in the completion of the joint clock law.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NonlinearVRJP

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Countable ι] [DecidableEq ι] (X : ι → Ω → ℝ) (hind : iIndepFun X P)
  (hlaw : ∀ i, HasLaw (X i) (expMeasure 1) P) (i : ι) {a : ℝ} (ha : 0 ≤ a)

include hind hlaw ha

/-- The exponential survival probability factors out for any Borel event
of the entire family of clocks. -/
theorem measure_clock_shift (B : Set (ι → ℝ)) (hB : MeasurableSet B) :
    P {ω | a < X i ω ∧ (fun j ↦ X j ω - if j = i then a else 0) ∈ B} =
      ENNReal.ofReal (Real.exp (-a)) * P {ω | (fun j ↦ X j ω) ∈ B} := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let U := ({i} : Set ι)ᶜ
  let Y := fun ω (j : U) ↦ X j ω
  have hm (j : ι) := (hlaw j).aemeasurable
  have hY : AEMeasurable Y P := AEMeasurable.of_eval fun j ↦ hm j
  have hi : IndepFun (X i) Y P := by
    have h := hind.congr fun j ↦ (hm j).ae_eq_mk
    have h' := h.indepFun_set {i} U disjoint_compl_right fun j ↦ (hm j).measurable_mk
    refine (h'.comp (measurable_pi_apply (⟨i,rfl⟩ : ({i} : Set ι))) measurable_id).congr
      (hm i).ae_eq_mk.symm ?_
    filter_upwards [ae_all_iff.mpr fun j ↦ (hm j).ae_eq_mk] with ω hω
    exact funext fun j ↦ (hω j).symm
  let F := fun (p : ℝ × (↥U → ℝ)) (j : ι) ↦ if h : j = i then p.1 else p.2 ⟨j, h⟩
  have hF : Measurable F := by
    refine Measurable.of_eval fun j ↦ ?_
    by_cases h : j = i
    · simp only [F, dite_eq_left h]
      exact measurable_fst
    · simp only [F, dite_eq_right h]
      exact (measurable_pi_apply _).comp measurable_snd
  have hlaw' := hi.hasLaw_prod (hlaw i) (show HasLaw Y (P.map Y) P from ⟨hY, rfl⟩)
  let C := {p : ℝ × (↥U → ℝ) | a < p.1 ∧ F (p.1 - a, p.2) ∈ B}
  have hC : MeasurableSet C :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((hF.comp ((measurable_fst.sub_const a).prodMk measurable_snd)) hB)
  have hshift : {ω | a < X i ω ∧ (fun j ↦ X j ω - if j = i then a else 0) ∈ B} =
      {ω | (X i ω, Y ω) ∈ C} := by
    ext ω
    have he : F (X i ω - a, Y ω) = fun j ↦ X j ω - if j = i then a else 0 := by
      funext j
      by_cases h : j = i <;> simp [F, h, Y]
    simp only [C, mem_ofPred_eq, he]
  have horig : {ω | (fun j ↦ X j ω) ∈ B} = {ω | F (X i ω, Y ω) ∈ B} := by
    ext ω
    have he : F (X i ω, Y ω) = fun j ↦ X j ω := by
      funext j
      by_cases h : j = i <;> simp [F, h, Y]
    simp only [mem_ofPred_eq, he]
  rw [hshift, horig, hlaw'.measure_eq (p := fun p ↦ p ∈ C) hC,
    hlaw'.measure_eq (p := fun p ↦ F p ∈ B) (hF hB)]
  change ((expMeasure 1).prod (P.map Y)) C =
    _ * ((expMeasure 1).prod (P.map Y)) (F ⁻¹' B)
  rw [Measure.prod_apply_symm hC, Measure.prod_apply_symm (hF hB),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y ↦ ?_
  exact expMeasure_one_shift ha (B := {x | F (x, y) ∈ B})
    ((hF.comp (measurable_id.prodMk measurable_const)) hB)

/-- Law of the translated family on the event that clock i exceeds a. -/
theorem map_clock_shift :
    (P.restrict {ω | a < X i ω}).map (fun ω j ↦ X j ω - if j = i then a else 0) =
      ENNReal.ofReal (Real.exp (-a)) • P.map (fun ω j ↦ X j ω) := by
  have hs : NullMeasurableSet {ω | a < X i ω} P :=
    nullMeasurableSet_lt aemeasurable_const (hlaw i).aemeasurable
  have hm : AEMeasurable (fun ω j ↦ X j ω - if j = i then a else 0) P :=
    AEMeasurable.of_eval fun j ↦ (hlaw j).aemeasurable.sub_const _
  have hx : AEMeasurable (fun ω j ↦ X j ω) P :=
    AEMeasurable.of_eval fun j ↦ (hlaw j).aemeasurable
  ext B hB
  rw [Measure.map_apply_of_aemeasurable hm.restrict hB, Measure.restrict_apply₀' hs,
    inter_comm, smul_apply, smul_eq_mul, Measure.map_apply_of_aemeasurable hx hB]
  exact measure_clock_shift X hind hlaw i ha B hB

/-- Version for events measurable up to a null set in the joint law. -/
theorem measure_clock_shift₀ (B : Set (ι → ℝ))
    (hB : NullMeasurableSet B (P.map (fun ω j ↦ X j ω))) :
    P {ω | a < X i ω ∧ (fun j ↦ X j ω - if j = i then a else 0) ∈ B} =
      ENNReal.ofReal (Real.exp (-a)) * P {ω | (fun j ↦ X j ω) ∈ B} := by
  have hs : NullMeasurableSet {ω | a < X i ω} P :=
    nullMeasurableSet_lt aemeasurable_const (hlaw i).aemeasurable
  have hm : AEMeasurable (fun ω j ↦ X j ω - if j = i then a else 0) P :=
    AEMeasurable.of_eval fun j ↦ (hlaw j).aemeasurable.sub_const _
  have hx : AEMeasurable (fun ω j ↦ X j ω) P :=
    AEMeasurable.of_eval fun j ↦ (hlaw j).aemeasurable
  have he := map_clock_shift X hind hlaw i ha
  have ht : NullMeasurableSet B ((P.restrict {ω | a < X i ω}).map
      (fun ω j ↦ X j ω - if j = i then a else 0)) := by
    rw [he]
    exact hB.mono_ac Measure.smul_absolutelyContinuous
  have h := congrArg (fun μ : Measure (ι → ℝ) ↦ μ B) he
  rw [Measure.map_apply₀ hm.restrict ht, Measure.restrict_apply₀' hs,
    inter_comm, smul_apply, smul_eq_mul, Measure.map_apply₀ hx hB] at h
  exact h

end NonlinearVRJP
