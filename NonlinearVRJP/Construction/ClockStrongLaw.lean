/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.ClockLaw
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.IdentDistribIndep

/-!
# Strong law for the clocks

For the array in `paper/main.tex`, lines 225–227, we apply Mathlib's real strong law
on each directed edge. On a finite graph we bound the errors on all edges at once.
-/

public section

open SimpleGraph MeasureTheory ProbabilityTheory Filter Topology

namespace NonlinearVRJP

/-- Each holding clock before rescaling has mean one. -/
theorem integral_id_expMeasure_one : ∫ x, x ∂expMeasure 1 = 1 := by
  have hm : Measurable (gammaPDF 1 1) := (measurable_gammaPDFReal 1 1).ennreal_ofReal
  have ht : ∀ᵐ x ∂volume, gammaPDF 1 1 x < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [expMeasure, gammaMeasure, integral_withDensity_eq_integral_toReal_smul hm ht]
  have hd : (fun x : ℝ ↦ (gammaPDF 1 1 x).toReal • x) =
      (Set.Ici 0).indicator (fun x ↦ x * Real.exp (-x)) := by
    funext x
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg zero_lt_one zero_lt_one x)]
    simp only [gammaPDFReal, Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero,
      one_mul, smul_eq_mul, Set.indicator, Set.mem_Ici]
    split
    · exact mul_comm _ _
    · exact zero_mul _
  rw [hd, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (show (0 : ℝ) < 1 + 1 from add_pos zero_lt_one zero_lt_one) zero_lt_one
  simpa only [add_sub_cancel_right, Real.rpow_one, one_mul, div_one, Real.one_rpow,
    Real.Gamma_add_one one_ne_zero, Real.Gamma_one] using h

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {Ω : Type*} [MeasurableSpace Ω]

/-- On a single event of probability one, the clock averages converge to one
on every directed edge. -/
theorem ae_tendsto_clock_average (hconn : G.Connected) (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hχ_indep : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hχ_law : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, ∀ e, Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range m, χ e k ω) / m)
      atTop (𝓝 1) := by
  have : Countable V := countable_of_connected hconn
  have : Countable G.Dart := Dart.toProd_injective.countable
  refine ae_all_iff.mpr fun e ↦ ?_
  have he : iIndepFun (χ e) P :=
    hχ_indep.precomp (g := fun k : ℕ ↦ (e, k)) (fun _ _ h ↦ congrArg Prod.snd h)
  have hmean : ∫ ω, χ e 0 ω ∂P = 1 := (hχ_law e 0).integral_eq.trans integral_id_expMeasure_one
  have h := strong_law_ae_real (χ e) (integrable_of_integral_eq_one hmean)
    (fun _ _ hne ↦ he.indepFun hne) (fun i ↦ (hχ_law e i).identDistrib (hχ_law e 0))
  rwa [hmean] at h

/-- For every positive slope there is a finite intercept common to all edges and all
partial sums of the clock array on a finite graph. -/
theorem ae_clock_sum_bound [Fintype V] (hconn : G.Connected)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hχ_indep : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hχ_law : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ e m, |(∑ k ∈ Finset.range m, χ e k ω) - m| ≤ ε * m + C := by
  classical
  filter_upwards [ae_tendsto_clock_average hconn P χ hχ_indep hχ_law] with ω hω
  intro ε hε
  let S (e : G.Dart) (m : ℕ) := ∑ k ∈ Finset.range m, χ e k ω
  have hev : ∀ᶠ m : ℕ in atTop, ∀ e, |S e m - m| ≤ ε * m := by
    refine eventually_all.mpr fun e ↦ ?_
    filter_upwards [Metric.tendsto_nhds.mp (hω e) ε hε, eventually_gt_atTop 0] with m hm hm0
    have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm0
    rw [Real.dist_eq] at hm
    rw [← div_le_iff₀ hp, ← abs_of_pos hp, ← abs_div]
    simpa only [sub_div, abs_of_pos hp, div_self hp.ne'] using hm.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  let F (p : G.Dart × ℕ) := |S p.1 p.2 - p.2|
  obtain ⟨B, hB⟩ := (((Set.finite_univ : (Set.univ : Set G.Dart).Finite).prod
    (Set.finite_Iio N)).image F).bddAbove
  refine ⟨max 0 B, le_max_left _ _, fun e m ↦ ?_⟩
  rcases le_or_gt N m with hm | hm
  · exact (hN m hm e).trans (le_add_of_nonneg_right (le_max_left _ _))
  · have hb : |S e m - m| ≤ B :=
      hB ⟨(e, m), ⟨Set.mem_univ _, hm⟩, rfl⟩
    exact (hb.trans (le_max_right _ _)).trans (le_add_of_nonneg_left
      (mul_nonneg hε.le (Nat.cast_nonneg _)))

/-- For the triangular array of Theorem 1.3, we allow a different clock array at
each scale. Only the clocks within each row need to be independent. The probability
that any partial sum violates the linear bound tends to zero as its intercept grows. -/
theorem tendsto_measure_clock_sum_error [Fintype V] (hconn : G.Connected)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : ℕ → G.Dart → ℕ → Ω → ℝ)
    (hχ_indep : ∀ n, iIndepFun (fun p : G.Dart × ℕ ↦ χ n p.1 p.2) P)
    (hχ_law : ∀ n e k, HasLaw (χ n e k) (expMeasure 1) P)
    (ε : ℝ) (hε : 0 < ε) {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) :
    Tendsto (fun n : ℕ ↦ P {ω | ∃ e m, ε * m + b n <
      |(∑ k ∈ Finset.range m, χ n e k ω) - m|}) atTop (𝓝 0) := by
  classical
  let X (n : ℕ) (ω : Ω) (p : G.Dart × ℕ) := χ n p.1 p.2 ω
  have heq (n : ℕ) : IdentDistrib (X 0) (X n) P P :=
    IdentDistrib.pi (fun p ↦ (hχ_law 0 p.1 p.2).identDistrib (hχ_law n p.1 p.2))
      (hχ_indep 0) (hχ_indep n)
  let E (t : ℝ) := {x : G.Dart × ℕ → ℝ | ∃ e m, ε * m + t <
    |(∑ k ∈ Finset.range m, x (e, k)) - m|}
  have hE (t : ℝ) : MeasurableSet (E t) := by
    simp only [E, Set.ofPred_exists]
    refine MeasurableSet.iUnion fun e ↦ MeasurableSet.iUnion fun m ↦ ?_
    refine measurableSet_lt measurable_const ?_
    simp only [← Real.norm_eq_abs]
    exact Measurable.norm (Measurable.sub (Finset.measurable_fun_sum _
      fun i _ ↦ measurable_pi_apply (e, i)) measurable_const)
  let A (t : ℝ) := X 0 ⁻¹' E t
  have hA (t : ℝ) : NullMeasurableSet (A t) P :=
    (heq 0).aemeasurable_fst.nullMeasurableSet_preimage (hE t)
  have hanti : Antitone A := by
    rintro t s hts ω ⟨e, m, h⟩
    exact ⟨e, m, lt_of_le_of_lt (add_le_add_right hts _) h⟩
  have hzero : P (⋂ t, A t) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_clock_sum_bound hconn P (χ 0) (hχ_indep 0) (hχ_law 0)] with ω hω
    obtain ⟨C, _, hC⟩ := hω ε hε
    intro h
    obtain ⟨e, m, hem⟩ := Set.mem_iInter.mp h C
    exact (hC e m).not_gt hem
  have ht := tendsto_measure_iInter_atTop hA hanti ⟨0, measure_ne_top P _⟩
  rw [hzero] at ht
  exact (ht.comp hb).congr fun n ↦ (heq n).measure_mem_eq (hE (b n))

end NonlinearVRJP
