/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.Cadlag
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A second moment bound for the maximum of a martingale

For the application of Doob's inequality in `paper/main.tex`, lines 2223–2229,
we first work with a finite set of times. For the running maximum Z of the
absolute value of M, we prove E[Z²] ≤ 2 E[Z |M(T)|] by induction. We then
pass to a countable dense set and apply right continuity.
-/

public section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal

namespace NonlinearVRJP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {X M : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- We integrate the increment of the running maximum against X. -/
private theorem integral_mul_submartingale_le (hX : Submartingale X ℱ P)
    (h₂ : ∀ u, MemLp (X u) 2 P) {s : ℝ≥0} (hs : s ≤ T)
    {D : Ω → ℝ} (hD : StronglyMeasurable[ℱ s] D) (hDi : MemLp D 2 P) (hd : 0 ≤ D) :
    (∫ ω, (X s * D) ω ∂P) ≤ ∫ ω, (X T * D) ω ∂P := by
  rw [← integral_condExp (f := X T * D) (ℱ.le s)]
  refine integral_mono_ae ((h₂ s).integrable_mul hDi) integrable_condExp ?_
  filter_upwards [hX.ae_le_condExp hs, condExp_mul_of_stronglyMeasurable_right hD
    ((h₂ T).integrable_mul hDi) (hX.integrable T)] with ω h h'
  rw [h']
  exact mul_le_mul_of_nonneg_right h (hd ω)

private theorem exists_finite_maximum (hX : Submartingale X ℱ P)
    (h₂ : ∀ u, MemLp (X u) 2 P) (t : ℕ → ℝ≥0) (ht : ∀ i, t i ≤ T) (s : Finset ℕ) :
    ∃ Z : Ω → ℝ, MemLp Z 2 P ∧ 0 ≤ Z ∧ (∀ i ∈ s, X (t i) ≤ Z) ∧
      (∀ u, (∀ i ∈ s, t i ≤ u) → StronglyMeasurable[ℱ u] Z) ∧
      (∫ ω, Z ω ^ 2 ∂P) ≤ 2 * ∫ ω, (X T * Z) ω ∂P := by
  induction s using Finset.induction_on_max_value t with
  | empty =>
    refine ⟨0, MemLp.zero, le_rfl, by simp, fun _ _ ↦ stronglyMeasurable_zero, ?_⟩
    simp
  | insert i s _ hmax ih =>
    obtain ⟨Z, hZ, hz, hdom, hmeas, hsq⟩ := ih
    let W := X (t i) ⊔ Z
    let D := W - Z
    have hW : MemLp W 2 P := (h₂ _).sup hZ
    have hzw : Z ≤ W := le_sup_right
    have hD : MemLp D 2 P := hW.sub hZ
    have hDm : StronglyMeasurable[ℱ (t i)] D := by
      let : MeasurableSpace Ω := ℱ (t i)
      exact ((hX.stronglyMeasurable _).sup (hmeas _ hmax)).sub (hmeas _ hmax)
    have hstep := integral_mul_submartingale_le hX h₂ (ht i) hDm hD (sub_nonneg.mpr hzw)
    refine ⟨W, hW, hz.trans hzw, ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact le_sup_left
      exact (hdom j hj).trans hzw
    · intro u hu
      let : MeasurableSpace Ω := ℱ u
      exact ((hX.stronglyMeasurable _).mono (ℱ.mono (hu i (Finset.mem_insert_self _ _)))).sup
        (hmeas u fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))
    have hdiff : (∫ ω, W ω ^ 2 ∂P) - (∫ ω, Z ω ^ 2 ∂P) ≤
        2 * ∫ ω, (X (t i) * D) ω ∂P := by
      rw [← integral_sub hW.integrable_sq hZ.integrable_sq, ← integral_const_mul]
      refine integral_mono (hW.integrable_sq.sub hZ.integrable_sq)
        (((h₂ _).integrable_mul hD).const_mul _) ?_
      intro ω
      change W ω ^ 2 - Z ω ^ 2 ≤ 2 * (X (t i) ω * (W ω - Z ω))
      rcases le_total (X (t i) ω) (Z ω) with h | h
      · rw [show W ω = Z ω from max_eq_right h]
        simp
      · rw [show W ω = X (t i) ω from max_eq_left h]
        nlinarith [sq_nonneg (X (t i) ω - Z ω)]
    rw [show X T * D = X T * W - X T * Z from mul_sub _ _ _,
      integral_sub' ((h₂ T).integrable_mul hW) ((h₂ T).integrable_mul hZ)] at hstep
    linarith only [hstep, hsq, hdiff]

private theorem exists_finite_maximum_sq_le (hX : Submartingale X ℱ P)
    (h₂ : ∀ u, MemLp (X u) 2 P) (t : ℕ → ℝ≥0) (ht : ∀ i, t i ≤ T) (s : Finset ℕ) :
    ∃ Z : Ω → ℝ, MemLp Z 2 P ∧ (∀ i ∈ s, X (t i) ≤ Z) ∧
      (∫ ω, Z ω ^ 2 ∂P) ≤ 4 * ∫ ω, X T ω ^ 2 ∂P := by
  obtain ⟨Z, hZ, -, hdom, -, hsq⟩ := exists_finite_maximum hX h₂ t ht s
  refine ⟨Z, hZ, hdom, ?_⟩
  have h : 4 * (∫ ω, (X T * Z) ω ∂P) ≤
      4 * (∫ ω, X T ω ^ 2 ∂P) + ∫ ω, Z ω ^ 2 ∂P := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((h₂ T).integrable_sq.const_mul 4) hZ.integrable_sq]
    refine integral_mono (((h₂ T).integrable_mul hZ).const_mul _)
      (((h₂ T).integrable_sq.const_mul _).add hZ.integrable_sq) ?_
    intro ω
    change 4 * (X T ω * Z ω) ≤ 4 * X T ω ^ 2 + Z ω ^ 2
    nlinarith only [sq_nonneg (2 * X T ω - Z ω)]
  linarith only [h, hsq]

private theorem exists_countable_maximum_sq_le (hM : Martingale M ℱ P)
    (h₂ : ∀ u, MemLp (M u) 2 P) (t : ℕ → ℝ≥0) (ht : ∀ i, t i ≤ T) :
    ∃ B : Ω → ℝ, Integrable (fun ω ↦ B ω ^ 2) P ∧
      (∫ ω, B ω ^ 2 ∂P) ≤ 4 * (∫ ω, M T ω ^ 2 ∂P) ∧
      ∀ᵐ ω ∂P, ∀ i, |M (t i) ω| ≤ B ω := by
  let X := M ⊔ -M
  have hX : Submartingale X ℱ P := hM.submartingale.sup hM.neg.submartingale
  have h₂' : ∀ u, MemLp (X u) 2 P := fun u ↦ (h₂ u).sup (h₂ u).neg
  have he : ∀ u ω, X u ω = |M u ω| := fun _ _ ↦ abs_eq_max_neg.symm
  choose Z hi hz hb using fun n ↦ exists_finite_maximum_sq_le hX h₂' t ht (Finset.range n)
  let U := fun n ω ↦ ENNReal.ofReal (Z n ω ^ 2)
  let V := fun ω ↦ liminf (fun n ↦ U n ω) atTop
  let C := 4 * (∫ ω, M T ω ^ 2 ∂P)
  have hU : ∀ n, AEMeasurable (U n) P :=
    fun n ↦ (hi n).integrable_sq.aemeasurable.ennreal_ofReal
  have hV : AEMeasurable V P := AEMeasurable.liminf hU
  have hbound : (∫⁻ ω, V ω ∂P) ≤ ENNReal.ofReal C := by
    refine (lintegral_liminf_le' (u := atTop) hU).trans ?_
    refine liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall ?_))
    intro n
    dsimp only [U]
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n).integrable_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [he, sq_abs, C] using hb n)
  have hfin := (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top).ne
  have hfin' := ae_lt_top' hV hfin
  refine ⟨fun ω ↦ √(V ω).toReal, ?_, ?_, ?_⟩
  · simp only [Real.sq_sqrt ENNReal.toReal_nonneg]
    exact integrable_toReal_of_lintegral_ne_top hV hfin
  · simp only [Real.sq_sqrt ENNReal.toReal_nonneg]
    rw [integral_toReal hV hfin']
    exact ENNReal.toReal_le_of_le_ofReal (by
      exact mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)) hbound
  · filter_upwards [hfin'] with ω hω
    intro i
    have h : ENNReal.ofReal (|M (t i) ω| ^ 2) ≤ V ω := by
      refine le_liminf_of_le (h := ?_)
      filter_upwards [eventually_gt_atTop i] with n hn
      have hle : |M (t i) ω| ≤ Z n ω := by
        rw [← he]
        exact hz n i (Finset.mem_range.mpr hn) ω
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) hle 2)
    exact Real.le_sqrt_of_sq_le ((ENNReal.ofReal_le_iff_le_toReal hω.ne).mp h)

/-- On every bounded time interval, we can dominate a càdlàg martingale by
a random variable whose second moment is at most four times the terminal
second moment. -/
theorem exists_martingale_maximum_sq_le (hM : Martingale M ℱ P)
    (h₂ : ∀ u, MemLp (M u) 2 P)
    (hp : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ M t ω)) (T : ℝ≥0) :
    ∃ B : Ω → ℝ, Integrable (fun ω ↦ B ω ^ 2) P ∧
      (∫ ω, B ω ^ 2 ∂P) ≤ 4 * (∫ ω, M T ω ^ 2 ∂P) ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, |M t ω| ≤ B ω := by
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let I := insert T (D ∩ Iic T)
  have hI : I.Countable := (hD.mono inter_subset_left).insert T
  obtain ⟨t, ht⟩ := hI.exists_surjective (show I.Nonempty from ⟨T, mem_insert _ _⟩)
  have hi : ∀ i, (t i).val ≤ T := by
    intro i
    rcases (t i).property with he | he
    · exact le_of_eq he
    · exact he.2
  obtain ⟨B, hB, hC, hb⟩ :=
    exists_countable_maximum_sq_le hM h₂ (fun i ↦ (t i).val) hi
  refine ⟨B, hB, hC, ?_⟩
  filter_upwards [hb, hp] with ω hω hpath
  have h : ∀ u ∈ I, |M u ω| ≤ B ω := by
    intro u hu
    obtain ⟨i, he⟩ := ht ⟨u, hu⟩
    simpa only [he] using hω i
  intro u hu
  rcases hu.eq_or_lt with rfl | hu
  · exact h _ (mem_insert _ _)
  by_contra! hgt
  have hnear : ∀ᶠ v in 𝓝[>] u, B ω < |M v ω| :=
    (hpath.1 u).abs.tendsto.eventually (Ioi_mem_nhds hgt)
  obtain ⟨v, hv, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
  obtain ⟨w, hw, hw₁, hw₂⟩ := hd.exists_between (lt_min hu hv)
  obtain ⟨hwT, hwv⟩ := lt_min_iff.mp hw₂
  exact (h w (Or.inr ⟨hw, hwT.le⟩)).not_gt (hsub ⟨hw₁, hwv⟩)

end NonlinearVRJP
