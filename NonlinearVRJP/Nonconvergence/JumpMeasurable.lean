/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.JumpPath
public import Mathlib.Probability.Process.Stopping

/-!
# Measurability of jumps at stopping times

For Proposition 4.1, condition (v) (`paper/main.tex`, lines 646–650),
we round the random time up to the next point on a uniform grid.
We evaluate the left limit along times strictly below the random time. We extend the process to
negative times by its value at zero.
-/

public section

open Set MeasureTheory Filter Topology
open scoped NNReal

namespace NonlinearVRJP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsComplete P] {M : ℝ≥0 → Ω → ℝ}

private lemma measurable_countable_choice {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ}
    (hf : ∀ n, Measurable (f n)) {r : α → ℕ} (hr : Measurable r) :
    Measurable (fun x ↦ f (r x) x) := by
  have h : Measurable (fun x : α × ℕ ↦ f x.2 x.1) := measurable_from_prod_countable_left hf
  exact h.comp (Measurable.prodMk measurable_id hr)

/-- At a fixed horizon, we can evaluate the process at any measurable
random time in the preceding interval, including a time just before S. -/
private lemma measurable_at_random_time (hm : StronglyAdapted ℱ M)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ M t ω))
    {t : ℝ≥0} {U : Ω → ℝ≥0} (hu : Measurable[ℱ t] U) (ht : ∀ ω, U ω ≤ t) :
    Measurable[ℱ t] (fun ω ↦ M (U ω) ω) := by
  let d (n : ℕ) : ℝ≥0 := n + 1
  let q (n : ℕ) (ω : Ω) := min t (⌈U ω * d n⌉₊ / d n)
  have hq (n : ℕ) : Measurable[ℱ t] (fun ω ↦ M (q n ω) ω) := by
    have hceil : Measurable (Nat.ceil : ℝ≥0 → ℕ) :=
      (show Monotone (Nat.ceil : ℝ≥0 → ℕ) from fun _ _ h ↦ Nat.ceil_mono h).measurable
    exact @measurable_countable_choice Ω (ℱ t) (fun k ↦ M (min t ((k : ℝ≥0) / d n)))
      (fun k ↦ (hm _).measurable.mono (ℱ.mono (min_le_left _ _)) le_rfl)
      _ (hceil.comp (hu.mul_const (d n)))
  intro A hA
  refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) ((Measurable.liminf hq) hA) ?_
  filter_upwards [hc] with ω hω
  have hlim : Tendsto (fun n ↦ q n ω) atTop (𝓝[≥] (U ω)) := by
    have hd (n) : 0 < d n := by unfold d; positivity
    have hl (n) : U ω ≤ q n ω :=
      le_min (ht ω) ((le_div_iff₀ (hd n)).mpr (Nat.le_ceil _))
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hl⟩
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_add (U ω)
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h hl
      (fun n ↦ (min_le_right _ _).trans ?_)
    rw [div_le_iff₀ (hd n), add_mul, div_mul_cancel₀ _ (hd n).ne']
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have h := (continuousWithinAt_Ioi_iff_Ici.mp (hω.1 (U ω))).tendsto.comp hlim
  exact iff_of_eq (congrArg (fun x ↦ x ∈ A) h.liminf_eq.symm)

private lemma measurable_jump_at_random_time (hm : StronglyAdapted ℱ M)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ M t ω))
    {t : ℝ≥0} {U : Ω → ℝ≥0} (hu : Measurable[ℱ t] U) (ht : ∀ ω, U ω ≤ t) :
    Measurable[ℱ t] (fun ω ↦ jumpAt (fun u ↦ M u.toNNReal ω) (U ω)) := by
  let F (ω : Ω) (u : ℝ) := M (max u 0).toNNReal ω
  let s (n : ℕ) (ω : Ω) := (U ω : ℝ) - 1 / (n + 1 : ℝ)
  have hs (n : ℕ) : Measurable[ℱ t] (fun ω ↦ F ω (s n ω)) := by
    apply measurable_at_random_time hm hc
      ((hu.coe_nnreal_real.sub_const _).max measurable_const).real_toNNReal
    intro ω
    apply le_trans _ (ht ω)
    exact Real.toNNReal_le_iff_le_coe.mpr
      (max_le (sub_le_self _ (by positivity)) (NNReal.coe_nonneg _))
  have hu' : Measurable[ℱ t] (fun ω ↦ F ω (U ω)) := by
    simpa only [F, max_eq_left (NNReal.coe_nonneg _), Real.toNNReal_coe] using
      measurable_at_random_time hm hc hu ht
  intro A hA
  refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P)
    ((hu'.sub (Measurable.liminf hs)) hA) ?_
  filter_upwards [hc] with ω hω
  have hlim : Tendsto (F ω) (𝓝[<] (U ω : ℝ)) (𝓝 (Function.leftLim (F ω) (U ω))) := by
    rcases eq_or_lt_of_le (show 0 ≤ U ω from bot_le) with h | h
    · rw [← h, NNReal.coe_zero]
      have h₀ : Tendsto (F ω) (𝓝[<] (0 : ℝ)) (𝓝 (M 0 ω)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu'
        simp only [F, max_eq_right (le_of_lt hu'), Real.toNNReal_zero]
      rwa [leftLim_eq_of_tendsto h₀]
    · have he : Tendsto (fun u : ℝ ↦ (max u 0).toNNReal)
          (𝓝[<] (U ω : ℝ)) (𝓝[<] U ω) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have h' := (continuous_real_toNNReal.comp
            (continuous_id.max (continuous_const (y := (0 : ℝ))))).tendsto (U ω : ℝ)
          simpa only [Function.comp_def, id_eq, max_eq_left (NNReal.coe_nonneg _),
            Real.toNNReal_coe] using h'.mono_left (nhdsWithin_le_nhds (s := Iio (U ω : ℝ)))
        · filter_upwards [self_mem_nhdsWithin] with u hu'
          exact (Real.toNNReal_lt_iff_lt_coe (le_max_right _ _)).mpr (max_lt hu' h)
      have h' : Tendsto (F ω) (𝓝[<] (U ω : ℝ))
          (𝓝 (Function.leftLim (fun t ↦ M t ω) (U ω))) :=
        (hω.tendsto_nhdsLT_leftLim _).comp he
      rwa [leftLim_eq_of_tendsto h']
  have he : Tendsto (fun n ↦ s n ω) atTop (𝓝[<] (U ω : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦
      sub_lt_self _ (by positivity)⟩
    simpa only [sub_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (U ω : ℝ)
  exact iff_of_eq (congrArg (fun x ↦ F ω (U ω) - x ∈ A) (hlim.comp he).liminf_eq.symm)

/-- For an adapted process with almost surely càdlàg paths, we can observe
the squared jump at the stopping time S. We take the jump to be zero
on the event S = ∞. -/
theorem measurable_sq_jumpAt_stoppingTime {S : Ω → WithTop ℝ≥0}
    (hm : StronglyAdapted ℱ M) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ M t ω))
    (hS : IsStoppingTime ℱ S) :
    Measurable[hS.measurableSpace] (fun ω ↦
      jumpAt (fun u ↦ M u.toNNReal ω) ((S ω).untopD 0 : ℝ≥0) ^ 2) := by
  let J (ω : Ω) (t : ℝ≥0) := jumpAt (fun u ↦ M u.toNNReal ω) t
  let Y (ω : Ω) := J ω ((S ω).untopD 0)
  suffices Measurable[hS.measurableSpace] Y from this.pow_const 2
  intro A hA
  have h (t : ℝ≥0) : MeasurableSet[ℱ t] (Y ⁻¹' A ∩ {ω | S ω ≤ t}) := by
    let U (ω : Ω) := (min (S ω) (t : WithTop ℝ≥0)).untopD 0
    have hu : Measurable[ℱ t] U :=
      ((hS.min_const t).measurable_of_le (i := t) (fun _ ↦ min_le_right _ _)).untopD _
    have ht (ω : Ω) : U ω ≤ t := by
      unfold U
      cases S ω with
      | top => rw [min_eq_right le_top]; exact le_rfl
      | coe s => rw [← WithTop.coe_min]; exact min_le_right _ _
    refine (((measurable_jump_at_random_time hm hc hu ht) hA).inter (hS t)).congr ?_
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
    exact and_congr_left fun hω ↦ by simp only [U, Y, J, min_eq_left hω]
  refine ⟨?_, h⟩
  have he : Y ⁻¹' A = (⋃ n : ℕ, Y ⁻¹' A ∩ {ω | S ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}) ∪
      ((fun _ : Ω ↦ (0 : ℝ)) ⁻¹' A ∩ {ω | S ω = ⊤}) := by
    ext ω
    simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_and_left]
    rcases eq_or_ne (S ω) ⊤ with hω | hω
    · simp [Y, hω, J, jumpAt_eq_zero_of_nonpos]
    · have hu : ∃ n : ℕ, S ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := by
        lift S ω to ℝ≥0 using hω with t
        exact ⟨⌈t⌉₊, WithTop.coe_le_coe.mpr (Nat.le_ceil _)⟩
      simp only [hu, hω, and_true, and_false, or_false]
  rw [he]
  exact (MeasurableSet.iUnion fun n : ℕ ↦ le_iSup ℱ (n : ℝ≥0) _ (h _)).union
    ((measurable_const hA).inter hS.measurableSet_eq_top')

end NonlinearVRJP
