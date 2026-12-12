/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.Cadlag

/-!
# A maximal inequality from an upper bound on the bracket

For the martingale estimate in `paper/main.tex`, lines 2223–2229 and 2260–2269,
we consider the martingale M² − A + C, where C is an upper bound for A.
We estimate the probability of a crossing on a finite set of times by
integrating on the disjoint events of the first crossing. By right continuity
we then pass to the full time interval.
-/

public section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace NonlinearVRJP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

/-- We integrate the terminal martingale on each first crossing event. -/
private lemma bound_first_crossing {ι : Type*} (t : ι → ℝ≥0) (ht : ∀ i, t i ≤ T)
    {E : ℝ≥0 → Set Ω} (hE : ∀ i, MeasurableSet[ℱ (t i)] (E (t i)))
    {Y : ℝ≥0 → Ω → ℝ} (hY : Martingale Y ℱ P) {b : ℝ}
    (hcross : ∀ i, ∀ᵐ ω ∂P, ω ∈ E (t i) → b ≤ Y (t i) ω) (s : Finset ι) :
    P.real (⋃ i ∈ s, E (t i)) * b ≤ ∫ ω in ⋃ i ∈ s, E (t i), Y T ω ∂P := by
  classical
  induction s using Finset.induction_on_max_value t with
  | empty => simp
  | insert i s _ hmax ih =>
    let D := ⋃ j ∈ s, E (t j)
    let F := E (t i) \ D
    have hD : MeasurableSet[ℱ (t i)] D :=
      MeasurableSet.biUnion s.countable_toSet fun j hj ↦ ℱ.mono (hmax j hj) _ (hE j)
    have hF : MeasurableSet[ℱ (t i)] F := MeasurableSet.diff (hE i) hD
    have hF' : MeasurableSet F := ℱ.le _ _ hF
    have hdis : Disjoint D F := disjoint_sdiff_right
    have he : (⋃ j ∈ insert i s, E (t j)) = D ∪ F := by
      rw [show D ∪ F = D ∪ E (t i) from union_sdiff_self, union_comm]
      ext ω
      simp only [D, mem_iUnion, Finset.mem_insert, mem_union, exists_prop]
      grind
    have hle : P.real F * b ≤ ∫ ω in F, Y T ω ∂P := by
      rw [← hY.setIntegral_eq (ht i) hF, ← smul_eq_mul, ← setIntegral_const]
      refine integral_mono_ae (integrable_const b) (hY.integrable _).integrableOn ?_
      filter_upwards [ae_restrict_mem hF', ae_restrict_of_ae (hcross i)] with ω hω h
      exact h hω.1
    rw [he, measureReal_union hdis hF' (measure_ne_top P D) (measure_ne_top P F),
      add_mul, setIntegral_union hdis hF'
      (hY.integrable T).integrableOn (hY.integrable T).integrableOn]
    exact add_le_add ih hle

private lemma bound_countable_crossing {ι : Type*} [Countable ι]
    (t : ι → ℝ≥0) (ht : ∀ i, t i ≤ T)
    {E : ℝ≥0 → Set Ω} (hE : ∀ i, MeasurableSet[ℱ (t i)] (E (t i)))
    {Y : ℝ≥0 → Ω → ℝ} (hY : Martingale Y ℱ P) {b : ℝ} (hb : 0 < b)
    (hcross : ∀ i, ∀ᵐ ω ∂P, ω ∈ E (t i) → b ≤ Y (t i) ω)
    (hn : 0 ≤ᵐ[P] Y T) :
    P.real (⋃ i, E (t i)) ≤ (∫ ω, Y T ω ∂P) / b := by
  classical
  let D (s : Finset ι) := ⋃ i ∈ s, E (t i)
  have hmono : Monotone D := by
    intro s u hsu ω hω
    simp only [D, mem_iUnion, exists_prop] at hω ⊢
    obtain ⟨i, hi, he⟩ := hω
    exact ⟨i, hsu hi, he⟩
  have he : (⋃ i, E (t i)) = ⋃ s, D s := by
    ext ω
    simp only [mem_iUnion, D, exists_prop]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨{i}, i, Finset.mem_singleton_self i, hi⟩,
      fun ⟨_, i, _, hi⟩ ↦ ⟨i, hi⟩⟩
  have hpos := div_nonneg (integral_nonneg_of_ae hn) hb.le
  apply ENNReal.toReal_le_of_le_ofReal hpos
  rw [he, hmono.measure_iUnion]
  refine iSup_le fun s ↦ (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) hpos).mpr ?_
  exact (le_div_iff₀ hb).mpr ((bound_first_crossing t ht hE hY hcross s).trans
    (setIntegral_le_integral (hY.integrable T) hn))

variable {M A : ℝ≥0 → Ω → ℝ} {L C : ℝ}

omit [IsProbabilityMeasure P] in
/-- We add the terminal time to the dense set, since a crossing may first
occur at T. -/
private lemma exists_countable_crossing (hp : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ M t ω))
    {S : ℝ≥0} (hST : S ≤ T) (L : ℝ) :
    ∃ D : Set ℝ≥0, D.Countable ∧ (∀ t ∈ D, t ∈ Icc S T) ∧
      {ω | ∃ t ∈ Icc S T, L < |M t ω|} =ᵐ[P] ⋃ t : D, {ω | L < |M t ω|} := by
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let I := insert T (D ∩ Icc S T)
  have hI (t : ℝ≥0) (ht : t ∈ I) : t ∈ Icc S T := by
    rcases ht with rfl | ht
    · exact ⟨hST, le_rfl⟩
    · exact ht.2
  refine ⟨I, (hD.mono inter_subset_left).insert T, hI, ?_⟩
  filter_upwards [hp] with ω hω
  simp only [mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨t, ⟨hs, ht⟩, h⟩
    rcases ht.eq_or_lt with rfl | ht
    · exact ⟨⟨t, mem_insert _ _⟩, h⟩
    have he : ∀ᶠ u in 𝓝[>] t, L < |M u ω| := (hω.1 t).abs.tendsto.eventually (Ioi_mem_nhds h)
    obtain ⟨v, hv, hv'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
    obtain ⟨u, hu, hu₁, hu₂⟩ := hd.exists_between (lt_min ht hv)
    obtain ⟨huT, huv⟩ := lt_min_iff.mp hu₂
    exact ⟨⟨u, Or.inr ⟨hu, hs.trans hu₁.le, huT.le⟩⟩, hv' ⟨hu₁, huv⟩⟩
  · rintro ⟨t, h⟩
    exact ⟨t, hI t t.2, h⟩

/-- Suppose that Y is a martingale with nonnegative terminal value. If Y is at least
b whenever |M| exceeds L, we can bound the crossing probability on any closed interval. -/
theorem measureReal_exists_lt_abs_of_martingale
    {S : ℝ≥0} (hST : S ≤ T) (hp : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ M t ω))
    (hm : ∀ t ∈ Icc S T, StronglyMeasurable[ℱ t] (M t))
    {Y : ℝ≥0 → Ω → ℝ} (hY : Martingale Y ℱ P) {b : ℝ} (hb : 0 < b)
    (hcross : ∀ t ∈ Icc S T, ∀ᵐ ω ∂P, L < |M t ω| → b ≤ Y t ω)
    (hn : 0 ≤ᵐ[P] Y T) :
    P.real {ω | ∃ t ∈ Icc S T, L < |M t ω|} ≤ (∫ ω, Y T ω ∂P) / b := by
  obtain ⟨D, hD, ht, hE⟩ := exists_countable_crossing hp hST L
  let : Countable D := hD.to_subtype
  rw [measureReal_congr hE]
  refine bound_countable_crossing (fun t : D ↦ t.val) (fun t ↦ (ht t t.2).2)
    (E := fun t ↦ {ω | L < |M t ω|}) ?_ hY hb (fun t ↦ hcross t (ht t t.2)) hn
  exact fun t ↦ measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (hm t (ht t t.2)).measurable)

/-- For a càdlàg martingale M starting at zero with M² − A a martingale,
we bound the probability that |M| exceeds L up to T. We only require that
A starts at zero and is bounded above by C up to T. -/
theorem measureReal_exists_lt_abs_of_bracket
    (hm : Martingale M ℱ P)
    (hma : Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) ℱ P)
    (hp : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ M t ω))
    (h0 : ∀ᵐ ω ∂P, M 0 ω = 0) (ha0 : ∀ᵐ ω ∂P, A 0 ω = 0)
    (hb : ∀ᵐ ω ∂P, ∀ t ≤ T, A t ω ≤ C) (hL : 0 < L) :
    P.real {ω | ∃ t : ℝ≥0, t ≤ T ∧ L < |M t ω|} ≤ C / L ^ 2 := by
  let Y := fun t ω ↦ M t ω ^ 2 - A t ω + C
  have hY : Martingale Y ℱ P := hma.add (martingale_const ℱ P C)
  have hcross (t : ℝ≥0) (ht : t ≤ T) : ∀ᵐ ω ∂P, L < |M t ω| → L ^ 2 ≤ Y t ω := by
    filter_upwards [hb] with ω hω
    intro he
    have hs := pow_le_pow_left₀ hL.le (show L ≤ |M t ω| from le_of_lt he) 2
    rw [sq_abs] at hs
    unfold Y
    linarith only [hs, hω t ht]
  have hn : 0 ≤ᵐ[P] Y T := by
    filter_upwards [hb] with ω hω
    change 0 ≤ M T ω ^ 2 - A T ω + C
    linarith only [sq_nonneg (M T ω), hω T le_rfl]
  have hmean : (∫ ω, Y T ω ∂P) = C := by
    have he : (∫ ω, Y 0 ω ∂P) = ∫ ω, Y T ω ∂P := by
      simpa using hY.setIntegral_eq (bot_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
    rw [← he]
    calc
      _ = ∫ _ω, C ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [h0, ha0] with ω hω hω'
        simp [Y, hω, hω']
      _ = C := by simp
  have h := measureReal_exists_lt_abs_of_martingale (bot_le : (0 : ℝ≥0) ≤ T) hp
    (fun t _ ↦ hm.stronglyMeasurable t) hY (pow_pos hL 2) (fun t ht ↦ hcross t ht.2) hn
  simpa only [mem_Icc, bot_le, true_and, hmean] using h

end NonlinearVRJP
