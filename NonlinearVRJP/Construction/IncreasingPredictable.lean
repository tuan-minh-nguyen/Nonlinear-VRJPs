/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Process.Predictable

/-!
# Predictability of an increasing process

In Proposition 5.1(a) we need a predictable version of the increasing process.
We first prove predictability when every path is continuous and nondecreasing.
For a complete filtration we then replace all exceptional paths by zero.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped NNReal

namespace NonlinearVRJP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {A : ℝ≥0 → Ω → ℝ}

/-- For an adapted process with continuous nondecreasing paths we can detect
a strict inequality at any positive time by testing a countable dense set of
earlier times. -/
theorem isStronglyPredictable_of_continuous_mono (ha : StronglyAdapted ℱ A)
    (hcont : ∀ ω, Continuous (fun t ↦ A t ω))
    (hmono : ∀ ω, Monotone (fun t ↦ A t ω)) :
    IsStronglyPredictable ℱ A := by
  apply Measurable.stronglyMeasurable
  refine measurable_of_Ioi fun x ↦ ?_
  let d := denseSeq ℝ≥0
  have he : Function.uncurry A ⁻¹' Ioi x =
      {⊥} ×ˢ (A ⊥ ⁻¹' Ioi x) ∪ ⋃ n, Ioi (d n) ×ˢ (A (d n) ⁻¹' Ioi x) := by
    ext ⟨t, ω⟩
    simp only [mem_preimage, mem_Ioi, Function.uncurry_apply_pair, mem_union, mem_prod,
      mem_singleton_iff, mem_iUnion]
    constructor
    · intro h
      rcases eq_bot_or_bot_lt t with rfl | ht
      · exact Or.inl ⟨rfl, h⟩
      right
      have hopen : IsOpen ((fun u ↦ A u ω) ⁻¹' Ioi x) := isOpen_Ioi.preimage (hcont ω)
      obtain ⟨s, hst, hs⟩ := exists_Ioc_subset_of_mem_nhds
        (hopen.mem_nhds (show t ∈ (fun u ↦ A u ω) ⁻¹' Ioi x from h)) ⟨⊥, ht⟩
      obtain ⟨n, hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
        (nonempty_Ioo.mpr hst)
      exact ⟨n, hn.2, hs ⟨hn.1, hn.2.le⟩⟩
    · rintro (⟨rfl, h⟩ | ⟨n, hn, h⟩)
      · exact h
      · exact h.trans_le (hmono ω hn.le)
  rw [he]
  exact (measurableSet_predictable_singleton_bot_prod
    ((ha ⊥).measurable measurableSet_Ioi)).union (MeasurableSet.iUnion fun n ↦
      measurableSet_predictable_Ioi_prod ((ha (d n)).measurable measurableSet_Ioi))

/-- Under completeness we choose a predictable process indistinguishable
from the given process, with every path continuous, nondecreasing and
starting from zero. -/
theorem exists_predictable_of_ae_continuous_mono [ℱ.IsComplete P] (ha : StronglyAdapted ℱ A)
    (hgood : ∀ᵐ ω ∂P, A 0 ω = 0 ∧ Continuous (fun t ↦ A t ω) ∧ Monotone (fun t ↦ A t ω)) :
    ∃ B : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ B ∧
      (∀ᵐ ω ∂P, ∀ t, B t ω = A t ω) ∧
      ∀ ω, B 0 ω = 0 ∧ Continuous (fun t ↦ B t ω) ∧ Monotone (fun t ↦ B t ω) := by
  classical
  let D := {ω | A 0 ω = 0 ∧ Continuous (fun t ↦ A t ω) ∧ Monotone (fun t ↦ A t ω)}
  let B := fun t ↦ D.indicator (A t)
  have he : ∀ᵐ ω ∂P, ∀ t, B t ω = A t ω :=
    hgood.mono fun _ h _ ↦ indicator_of_mem (s := D) h _
  have hb : StronglyAdapted ℱ B := by
    intro t
    apply Measurable.stronglyMeasurable
    intro s hs
    refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) ((ha t).measurable hs) ?_
    filter_upwards [he] with ω hω
    exact iff_of_eq (congrArg (fun x ↦ x ∈ s) (hω t))
  have hB : ∀ ω, B 0 ω = 0 ∧ Continuous (fun t ↦ B t ω) ∧ Monotone (fun t ↦ B t ω) := by
    intro ω
    by_cases h : ω ∈ D
    · simp only [B, indicator_of_mem h]
      exact h
    · simp only [B, indicator_of_notMem h]
      exact ⟨trivial, continuous_const, monotone_const⟩
  exact ⟨B, isStronglyPredictable_of_continuous_mono hb (fun ω ↦ (hB ω).2.1)
    (fun ω ↦ (hB ω).2.2), he, hB⟩

end NonlinearVRJP
