/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Positivity

/-!
# Increments of linear combinations stopped at deterministic times

For Theorem 1.3 in `paper/main.tex`, lines 2286–2292, we extend the
increment estimates to the linear combinations of stopped martingales
and their predictable quadratic variations. We also establish convergence
in probability for finite weighted sums of the covariations.
-/

public section

open MeasureTheory Filter Set Topology
open scoped NNReal

namespace NonlinearVRJP

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}

private lemma abs_sum_const_mul_sub_le (w : ι → ℝ) {f g : ι → ℝ} {d : ℝ}
    (h : ∀ i, |f i - g i| ≤ d) :
    |(∑ i, w i * f i) - ∑ i, w i * g i| ≤ (∑ i, |w i|) * d := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

private lemma sub_min_time_le {s t : ℝ≥0} (hst : s ≤ t) (a : ℝ≥0) :
    ((min t a : ℝ≥0) : ℝ) - (min s a : ℝ≥0) ≤ (t : ℝ) - s := by
  rcases le_total s a with hsa | hsa
  · rw [min_eq_left hsa]
    exact sub_le_sub (show ((min t a : ℝ≥0) : ℝ) ≤ t from min_le_left t a) le_rfl
  rw [min_eq_right hsa, min_eq_right (hsa.trans hst), sub_self]
  exact sub_nonneg.mpr (show (s : ℝ) ≤ t from hst)

/-- The same estimate holds for all stopping times in a fixed finite family.
We allow repeated indices and weights of either sign. -/
theorem exists_stopped_projection_bounds {T : ℝ≥0}
    {M : ℕ → ι → ℝ≥0 → Ω → ℝ} {H : ℕ → ι → ι → ℝ≥0 → Ω → ℝ}
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) {K : ℝ} (hK : 0 < K)
    (hb : ∀ᵐ ω ∂P, ∀ n i j, H n i j 0 ω = 0 ∧
      ∀ s t : ℝ≥0, s ≤ t → (t : ℝ) ≤ T →
        |H n i j t ω - H n i j s ω| ≤ K * ((t : ℝ) - s) ∧
        |M n i t ω - M n i s ω| ≤ K / r n + K * r n * ((t : ℝ) - s))
    (τ : ι → ℝ≥0) (w : ι → ℝ) :
    let Y := fun n t ω ↦ ∑ i, w i * M n i (min t (τ i)) ω
    let A := fun n t ω ↦ ∑ i, ∑ j, (w i * w j) * H n i j (min t (min (τ i) (τ j))) ω
    ∃ L > (0 : ℝ), ∀ n, ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      |A n t ω - A n s ω| ≤ L * ((t : ℝ) - s) ∧
      |Y n t ω - Y n s ω| ≤ L / r n + L * r n * ((t : ℝ) - s) := by
  intro Y A
  let W := ∑ i, |w i|
  let L := max K (max (W * (W * K)) (W * K))
  have h₁ : W * (W * K) ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : W * K ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L, hK.trans_le (le_max_left _ _), fun n ↦ ?_⟩
  filter_upwards [hb] with ω hω
  intro s t hst ht
  have hd : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr (show (s : ℝ) ≤ t from hst)
  have hs (i j : ι) (a : ℝ≥0) := (hω n i j).2 (min s a) (min t a)
    (min_le_min_right _ hst) (show min t a ≤ T from (min_le_left _ _).trans ht)
  constructor
  · have h (i j : ι) : |H n i j (min t (min (τ i) (τ j))) ω -
        H n i j (min s (min (τ i) (τ j))) ω| ≤ K * ((t : ℝ) - s) :=
      (hs i j _).1.trans (mul_le_mul_of_nonneg_left (sub_min_time_le hst _) hK.le)
    have hh := abs_sum_const_mul_sub_le w (fun i ↦ abs_sum_const_mul_sub_le w (h i))
    simp only [A, mul_assoc, ← Finset.mul_sum]
    refine hh.trans ?_
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h₁ hd
  · have h (i : ι) : |M n i (min t (τ i)) ω - M n i (min s (τ i)) ω| ≤
        K / r n + K * r n * ((t : ℝ) - s) :=
      (hs i i _).2.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (sub_min_time_le hst _) (mul_pos hK (hr n)).le))
    refine (abs_sum_const_mul_sub_le w h).trans ?_
    rw [mul_add, ← mul_div_assoc, ← mul_assoc, ← mul_assoc]
    exact add_le_add (div_le_div_of_nonneg_right h₂ (hr n).le)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (hr n).le) hd)

/-- We pass to the limit in a finite weighted sum by bounding the probability
of a union of deviation events. -/
theorem tendstoInMeasure_sum_const_mul {f : ℕ → ι → Ω → ℝ} {b : ι → ℝ}
    (h : ∀ i, TendstoInMeasure P (fun n ω ↦ f n i ω) atTop (fun _ ↦ b i)) (w : ι → ℝ) :
    TendstoInMeasure P (fun n ω ↦ ∑ i, w i * f n i ω) atTop (fun _ ↦ ∑ i, w i * b i) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  let W := ∑ i, |w i|
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let δ := ε / (W + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hd : W * δ < ε := by
    calc
      _ < (W + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hlim := tendsto_finsetSum Finset.univ
    (fun i _ ↦ tendstoInMeasure_iff_norm.mp (h i) δ hδ)
  rw [Finset.sum_const_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ bot_le) fun n ↦ ?_
  let A := fun i ↦ {ω | δ ≤ ‖f n i ω - b i‖}
  refine le_trans (measure_mono ?_) (measure_iUnion_fintype_le P A)
  intro ω hω
  by_contra hu
  have hb (i : ι) : |f n i ω - b i| ≤ δ := by
    rw [← Real.norm_eq_abs]
    exact (lt_of_not_ge fun ha ↦ hu (mem_iUnion.mpr ⟨i, ha⟩)).le
  exact (show ε ≤ ‖(∑ i, w i * f n i ω) - ∑ i, w i * b i‖ from hω).not_gt
    ((Real.norm_eq_abs _).trans_lt ((abs_sum_const_mul_sub_le w hb).trans_lt hd))

end NonlinearVRJP
