/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.JumpStopping
import Mathlib.Probability.Process.HittingTime

/-!
# Stopping the bracket and the martingale

For Proposition 4.1 (`paper/main.tex`, lines 612–658), we stop the
bracket at a deterministic level and stop the martingale at its first
exit or at the bracket stopping time, whichever is earlier. We bound
the overshoot by the jump of the martingale at the stopping time.
-/

public section

open Set MeasureTheory Filter Topology
open scoped NNReal

namespace NonlinearVRJP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsComplete P] [ℱ.IsRightContinuous]

/-- We detect a strict crossing before t by observations on a
countable dense set. The filtration is complete, so it suffices to
have right continuity almost surely. -/
private lemma stopping_hitting_gt {X : ℝ≥0 → Ω → ℝ} {s : ℝ≥0}
    (hm : ∀ t, s ≤ t → Measurable[ℱ t] (X t))
    (hc : ∀ᵐ ω ∂P, IsRightContinuous (fun t ↦ X t ω)) (b : ℝ) (T : ℝ≥0) :
    IsStoppingTime ℱ (fun ω ↦ ((hittingBtwn X (Ioi b) s T ω : ℝ≥0) : WithTop ℝ≥0)) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  simp only [WithTop.coe_lt_coe]
  rcases lt_or_ge T t with ht | ht
  · have h (ω : Ω) : hittingBtwn X (Ioi b) s T ω < t := (hittingBtwn_le ω).trans_lt ht
    simp [h]
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hE : MeasurableSet[ℱ t] (⋃ r ∈ D ∩ Ico s t, {ω | b < X r ω}) :=
    MeasurableSet.biUnion (hD.mono inter_subset_left) fun r hr ↦
      ℱ.mono hr.2.2.le _ (hm r hr.2.1 measurableSet_Ioi)
  refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) hE ?_
  filter_upwards [hc] with ω hω
  simp only [mem_ofPred_eq, hittingBtwn_lt_iff t ht, mem_Ioi, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨r, hr, h⟩
    have he : ∀ᶠ u in 𝓝[>] r, b < X u ω := (hω r).tendsto.eventually (Ioi_mem_nhds h)
    obtain ⟨v, hv, hv'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
    obtain ⟨u, hu, hu₁, hu₂⟩ := hd.exists_between (lt_min hr.2 hv)
    exact ⟨u, ⟨hu, hr.1.trans hu₁.le, (lt_min_iff.mp hu₂).1⟩,
      hv' ⟨hu₁, (lt_min_iff.mp hu₂).2⟩⟩
  · rintro ⟨u, ⟨-, hu⟩, h⟩
    exact ⟨u, hu, h⟩

omit mΩ in
/-- At a strict crossing before T the value is at least the level.
We include the case where the infimum is not a strict crossing. -/
private lemma le_hitting_value {X : ℝ≥0 → Ω → ℝ} {ω : Ω} {s T : ℝ≥0} {b : ℝ}
    (hc : IsRightContinuous (fun t ↦ X t ω)) (h : hittingBtwn X (Ioi b) s T ω < T) :
    b ≤ X (hittingBtwn X (Ioi b) s T ω) ω := by
  let t := hittingBtwn X (Ioi b) s T ω
  by_contra! hlt
  have he : ∀ᶠ u in 𝓝[>] t, X u ω < b := (hc t).tendsto.eventually (Iio_mem_nhds hlt)
  obtain ⟨v, hv, hv'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨u, hu, hu'⟩ := (hittingBtwn_lt_iff (min T v) (min_le_left _ _)).mp
    (lt_min h (show t < v from hv))
  have hl : t ≤ u := hittingBtwn_le_of_mem hu.1 (hu.2.le.trans (min_le_left _ _)) hu'
  rcases hl.eq_or_lt with rfl | htu
  · exact hlt.not_ge (le_of_lt hu')
  · exact (show X u ω < b from hv' ⟨htu, (lt_min_iff.mp hu.2).2⟩).not_ge (le_of_lt hu')

/-- The left limit on the nonnegative half-line agrees at every
positive time with the one in the definition of the jump. -/
private lemma jumpAt_eq_sub_leftLim {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    {t : ℝ≥0} (ht : 0 < t) :
    jumpAt (fun u ↦ f u.toNNReal) t = f t - Function.leftLim f t := by
  have he : Tendsto (fun u : ℝ ↦ (max u 0).toNNReal) (𝓝[<] (t : ℝ)) (𝓝[<] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc := (continuous_real_toNNReal.comp
        (continuous_id.max (continuous_const (y := (0 : ℝ))))).tendsto (t : ℝ)
      simpa only [Function.comp_def, id_eq, max_eq_left (NNReal.coe_nonneg t), Real.toNNReal_coe] using
        hc.mono_left (nhdsWithin_le_nhds (s := Iio (t : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact (Real.toNNReal_lt_iff_lt_coe (le_max_right _ _)).mpr (max_lt hu ht)
  have hl : Tendsto (fun u : ℝ ↦ f (max u 0).toNNReal) (𝓝[<] (t : ℝ))
      (𝓝 (Function.leftLim f t)) := (hf.tendsto_nhdsLT_leftLim t).comp he
  rw [jumpAt, leftLim_eq_of_tendsto hl,
    max_eq_left (NNReal.coe_nonneg t), Real.toNNReal_coe]

private lemma abs_sub_le_add_jump {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    {s t : ℝ≥0} (hst : s ≤ t) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ u ∈ Ico s t, |f u - f s| ≤ b) :
    |f t - f s| ≤ b + |jumpAt (fun u ↦ f u.toNNReal) t| := by
  rcases hst.eq_or_lt with rfl | hst
  · rw [sub_self, abs_zero]
    exact add_nonneg hb (abs_nonneg _)
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, hst⟩
  have hl : |Function.leftLim f t - f s| ≤ b := by
    apply le_of_tendsto ((hf.tendsto_nhdsLT_leftLim t).sub_const (f s)).abs
    filter_upwards [Ioo_mem_nhdsLT hst] with u hu
    exact h u ⟨hu.1.le, hu.2⟩
  rw [jumpAt_eq_sub_leftLim hf (lt_of_le_of_lt (bot_le : 0 ≤ s) hst), add_comm b]
  exact (abs_sub_le _ _ _).trans (add_le_add_right hl _)

/-- We stop at U when the bracket increment crosses C a² or time T
is reached. We stop earlier at S if the absolute martingale increment
crosses K a. The bracket is continuous, while the martingale can
overshoot its level by at most the absolute value of its jump at S. -/
theorem exists_exit_stops {M B : ℝ≥0 → Ω → ℝ}
    (hm : StronglyAdapted ℱ M) (hb : StronglyAdapted ℱ B)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ M t ω))
    (hbpath : ∀ ω, Continuous (fun t ↦ B t ω) ∧ Monotone (fun t ↦ B t ω))
    {s T : ℝ≥0} (hst : s ≤ T) {C K a : ℝ} (hC : 0 < C) (hK : 0 < K) (ha : 0 < a) :
    ∃ S U : Ω → ℝ≥0,
      IsStoppingTime ℱ (fun ω ↦ (S ω : WithTop ℝ≥0)) ∧
      IsStoppingTime ℱ (fun ω ↦ (U ω : WithTop ℝ≥0)) ∧
      (∀ ω, s ≤ S ω) ∧ (∀ ω, S ω ≤ U ω) ∧ (∀ ω, U ω ≤ T) ∧
      (∀ ω, B (U ω) ω - B s ω ≤ C * a ^ 2) ∧
      (∀ ω, B T ω - B s ω < C * a ^ 2 → U ω = T) ∧
      ∀ᵐ ω ∂P, (S ω < U ω → K * a ≤ |M (S ω) ω - M s ω|) ∧
        |M (S ω) ω - M s ω| ≤ K * a + |jumpAt (fun t ↦ M t.toNNReal ω) (S ω)| ∧
        (|jumpAt (fun t ↦ M t.toNNReal ω) (S ω)| ≤ a →
          |M (S ω) ω - M s ω| ≤ (K + 1) * a) := by
  let Y := fun t ω ↦ B t ω - B s ω
  let X := fun t ω ↦ |M t ω - M s ω|
  let U := hittingBtwn Y (Ioi (C * a ^ 2)) s T
  let V := hittingBtwn X (Ioi (K * a)) s T
  let S := fun ω ↦ min (V ω) (U ω)
  have hU : IsStoppingTime ℱ (fun ω ↦ (U ω : WithTop ℝ≥0)) := by
    refine stopping_hitting_gt (P := P) (X := Y) ?_ ?_ _ _
    · exact fun t ht ↦ ((hb t).sub ((hb s).mono (ℱ.mono ht))).measurable
    · exact Eventually.of_forall fun ω ↦ ((hbpath ω).1.sub continuous_const).isRightContinuous
  have hX (ω : Ω) (hω : IsCadlag (fun t ↦ M t ω)) : IsRightContinuous (fun t ↦ X t ω) :=
    fun t ↦ ((hω.1 t).sub continuousWithinAt_const).abs
  have hV : IsStoppingTime ℱ (fun ω ↦ (V ω : WithTop ℝ≥0)) := by
    refine stopping_hitting_gt (P := P) (X := X) ?_ (hc.mono hX) _ _
    exact fun t ht ↦ continuous_abs.measurable.comp
      ((hm t).sub ((hm s).mono (ℱ.mono ht))).measurable
  have hs (ω) : s ≤ S ω := le_min (le_hittingBtwn hst ω) (le_hittingBtwn hst ω)
  have hu (ω) : U ω ≤ T := hittingBtwn_le ω
  have hS : IsStoppingTime ℱ (fun ω ↦ (S ω : WithTop ℝ≥0)) := by
    simp only [S, WithTop.coe_min]
    exact hV.min hU
  refine ⟨S, U, hS, hU, hs, fun _ ↦ min_le_right _ _, hu, ?_, ?_, ?_⟩
  · intro ω
    have hsu : s ≤ U ω := le_hittingBtwn hst ω
    rcases hsu.eq_or_lt with he | hlt
    · rw [← he, sub_self]
      exact (mul_pos hC (pow_pos ha _)).le
    have : (𝓝[<] (U ω)).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, hlt⟩
    apply le_of_tendsto (((hbpath ω).1.tendsto (U ω)).mono_left
      (nhdsWithin_le_nhds (s := Iio (U ω))) |>.sub_const (B s ω))
    filter_upwards [Ioo_mem_nhdsLT hlt] with u h
    exact le_of_not_gt (notMem_of_lt_hittingBtwn h.2 h.1.le)
  · intro ω h
    refine le_antisymm (hu ω) (le_of_not_gt fun hlt ↦ ?_)
    obtain ⟨u, hu', h'⟩ := (hittingBtwn_lt_iff T le_rfl).mp hlt
    exact (show C * a ^ 2 < B u ω - B s ω from h').not_ge
      ((sub_le_sub ((hbpath ω).2 hu'.2.le) le_rfl).trans h.le)
  filter_upwards [hc] with ω hω
  have hupper : |M (S ω) ω - M s ω| ≤ K * a +
      |jumpAt (fun t ↦ M t.toNNReal ω) (S ω)| := by
    apply abs_sub_le_add_jump (f := fun t ↦ M t ω) hω (hs ω) (mul_pos hK ha).le
    intro u h
    have huv : u < V ω := h.2.trans_le (min_le_left _ _)
    exact le_of_not_gt (notMem_of_lt_hittingBtwn huv h.1)
  refine ⟨?_, hupper, ?_⟩
  · intro hlt
    have hv : V ω < U ω := (min_lt_iff.mp hlt).resolve_right (lt_irrefl _)
    change K * a ≤ X (min (V ω) (U ω)) ω
    rw [min_eq_left hv.le]
    exact le_hitting_value (hX ω hω) (hv.trans_le (hu ω))
  · intro hj
    rw [add_mul, one_mul]
    exact hupper.trans (add_le_add le_rfl hj)

end NonlinearVRJP
