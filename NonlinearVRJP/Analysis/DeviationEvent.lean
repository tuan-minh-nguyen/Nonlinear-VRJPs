/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.LocalTimeStability
public import NonlinearVRJP.Construction.Measurability

/-!
# Measurability of the uniform deviation in Theorem 1.3

For the event in `paper/main.tex`, lines 153–164, we can test the strict
inequality at a countable dense set of times, almost surely.
-/

public section

open SimpleGraph MeasureTheory ProbabilityTheory TopologicalSpace Set

namespace NonlinearVRJP

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]

private theorem nullMeasurableSet_exists_time {P : Measure Ω} {T : ℝ} (hT : 0 < T)
    {f : Ω → ℝ → V → ℝ} (hm : ∀ t v, AEMeasurable (fun ω ↦ f ω t v) P)
    (hc : ∀ᵐ ω ∂P, ∀ v, ContinuousOn (fun t ↦ f ω t v) (Icc 0 T)) (ε : ℝ) :
    NullMeasurableSet {ω | ∃ v, ∃ t ∈ Icc 0 T, ε < f ω t v} P := by
  have : Nonempty (Icc 0 T) := ⟨⟨0, le_rfl, hT.le⟩⟩
  let t := denseSeq (Icc 0 T)
  have h : NullMeasurableSet (⋃ v, ⋃ k, {ω | ε < f ω (t k) v}) P :=
    NullMeasurableSet.iUnion fun v ↦ NullMeasurableSet.iUnion fun k ↦
      nullMeasurableSet_lt aemeasurable_const (hm _ v)
  refine h.congr ?_
  filter_upwards [hc] with ω hω
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨v, k, hk⟩
    exact ⟨v, t k, (t k).2, hk⟩
  · rintro ⟨v, s, hs, he⟩
    refine ⟨v, ?_⟩
    exact (denseRange_denseSeq (Icc 0 T)).exists_mem_open
      (isOpen_lt (continuous_const (y := ε)) (hω v).domRestrict) ⟨⟨s, hs⟩, he⟩

variable [Nontrivial V] {G : SimpleGraph V} [G.LocallyFinite]

/-- For every positive scale, the deviation event in Theorem 1.3 belongs to
the completion of the probability space of the clocks. -/
theorem nullMeasurableSet_rescaled_localTime_deviation (hconn : G.Connected)
    {ϑ : V → ℝ} (hϑ : ∀ v, 0 < ϑ v) {α : ℝ} (hα : 1 < α) (ρ : V)
    {y : ℝ → V → ℝ} (hy : ∀ t, 0 ≤ t → HasDerivWithinAt y
      (fun v ↦ y t v ^ α / ∑ u, y t u ^ α) (Ici 0) t)
    (P : Measure Ω) [IsProbabilityMeasure P] (χ : ℕ → G.Dart → ℕ → Ω → ℝ)
    (hχ_indep : ∀ n, iIndepFun (fun p : G.Dart × ℕ ↦ χ n p.1 p.2) P)
    (hχ_law : ∀ n e k, HasLaw (χ n e k) (expMeasure 1) P)
    {T : ℝ} (hT : 0 < T) (ε : ℝ) {n : ℕ} (hn : 0 < n) :
    NullMeasurableSet {ω | ∃ v, ∃ t ∈ Icc 0 T, ε <
      |localTime (neighborSet_nonempty_of_connected hconn) (fun s ↦ s ^ α)
          (fun v ↦ (n : ℝ) * ϑ v) ρ (fun e k ↦ χ n e k ω) v (n * t) / n - y t v|} P := by
  have hr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hG := neighborSet_nonempty_of_connected hconn
  have hnn := (ae_clock_regular hconn P (χ n) (hχ_indep n) (hχ_law n)).mono fun _ h ↦ h.1
  let x := fun ω t v ↦ localTime hG (fun s ↦ s ^ α) (fun v ↦ (n : ℝ) * ϑ v)
    ρ (fun e k ↦ χ n e k ω) v (n * t) / n
  refine nullMeasurableSet_exists_time (f := fun ω t v ↦ |x ω t v - y t v|) hT ?_ ?_ ε
  · obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image ϑ Finset.univ_nonempty
    have hmin (v : V) : (n : ℝ) * ϑ i ≤ (n : ℝ) * ϑ v :=
      mul_le_mul_of_nonneg_left (hi v (Finset.mem_univ v)) hr.le
    have hpos := mul_pos hr (hϑ i)
    have hw (s : ℝ) (hs : (n : ℝ) * ϑ i ≤ s) : 0 < s ^ α :=
      Real.rpow_pos_of_pos (hpos.trans_le hs) _
    have hmono : MonotoneOn (fun s ↦ s ^ α) (Ici ((n : ℝ) * ϑ i)) :=
      fun _ ha _ _ hab ↦ Real.rpow_le_rpow (hpos.le.trans ha) hab (zero_le_one.trans hα.le)
    intro t v
    have hm : AEMeasurable (fun ω ↦ x ω t v) P :=
      (aemeasurable_localTime hG ρ hw hmono hmin
        (fun e k ↦ (hχ_law n e k).aemeasurable) hnn v
        (aemeasurable_const (b := (n : ℝ) * t))).div_const n
    exact continuous_id.abs.measurable.comp_aemeasurable (hm.sub aemeasurable_const)
  · have hyc : ContinuousOn y (Icc 0 T) := fun t ht ↦
      (hy t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
    filter_upwards [hnn] with ω hω v
    have hx : Continuous (x ω) := (continuous_rescaled_localTime hG hϑ α ρ hr hω).1
    exact (((continuous_apply v).comp hx).continuousOn.sub
      ((continuous_apply v).comp_continuousOn hyc)).abs

end NonlinearVRJP
