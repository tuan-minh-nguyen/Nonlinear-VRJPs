/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Appendix.WeightedSeriesBasic
import Mathlib.Order.SuccPred.IntervalSucc

/-!
# Mean occupation measure of the exponential arrival times

For Lemma B.3 (`paper/main.tex`, lines 2395–2414), we compute the expectation
of a nonnegative function summed over the arrival times. We integrate over
each interarrival time and then partition the positive half-line.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace NonlinearVRJP

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ η : ℕ → Ω → ℝ}

private lemma measurable_lintegral_Ioc_add {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun p : ℝ × ℝ ↦ ∫⁻ u in Ioc p.1 (p.1 + p.2), F u) := by
  simp_rw [← lintegral_indicator measurableSet_Ioc]
  apply Measurable.lintegral_prod_right
  exact (hF.comp measurable_snd).indicator
    ((measurableSet_lt measurable_fst.fst measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.fst.add measurable_fst.snd)))

private lemma lintegral_arrival_eq_lintegral_Ioc
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) (t : ℝ) :
    (∫⁻ x, F (t + x) ∂expMeasure 1) =
      ∫⁻ x, ∫⁻ u in Ioc t (t + x), F u ∂volume ∂expMeasure 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have htail (s : ℝ) (hs : 0 ≤ s) :
      expMeasure 1 (Ioi s) = ENNReal.ofReal (Real.exp (-s)) := by
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
    change (expMeasure 1).real (Ioi s) = _
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
      cdf_expMeasure_eq zero_lt_one, ite_eq_left hs, one_mul, sub_sub_cancel]
  have haux (x : ℝ) :
      (∫⁻ u in Ioc t (t + x), F u) =
        ∫⁻ u in Ioi t, (Ioi (u - t)).indicator (fun _ ↦ F u) x := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun u ↦ ?_
    simp [indicator, sub_lt_iff_lt_add', ite_and]
  have hm : Measurable (fun p : ℝ × ℝ ↦ (Ioi (p.2 - t)).indicator (fun _ ↦ F p.2) p.1) :=
    (hF.comp measurable_snd).indicator
      (measurableSet_lt (measurable_snd.sub_const t) measurable_fst)
  simp_rw [lintegral_add_expMeasure_one hF, haux]
  rw [lintegral_lintegral_swap (f := fun x u ↦ (Ioi (u - t)).indicator (fun _ ↦ F u) x)
    hm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  rw [lintegral_indicator measurableSet_Ioi, lintegral_const, Measure.restrict_apply_univ,
    htail _ (sub_nonneg.mpr (le_of_lt hu))]

private lemma lintegral_arrival_step (hi : iIndepFun ξ P)
    (hξ : ∀ n, HasLaw (ξ n) (expMeasure 1) P) {F : ℝ → ℝ≥0∞} (hF : Measurable F)
    (n : ℕ) :
    (∫⁻ ω, F (∑ k ∈ Finset.range (n + 1), ξ k ω) ∂P) =
      ∫⁻ ω, ∫⁻ u in Ioc (∑ k ∈ Finset.range n, ξ k ω)
        (∑ k ∈ Finset.range (n + 1), ξ k ω), F u ∂volume ∂P := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let T := fun ω ↦ ∑ k ∈ Finset.range n, ξ k ω
  have hT : AEMeasurable T P := Finset.aemeasurable_fun_sum _ (fun i _ ↦ (hξ i).aemeasurable)
  have hi' : IndepFun T (ξ n) P := by
    simpa only [T, ← Finset.sum_apply] using
      hi.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hξ i).aemeasurable) (i := n) Finset.notMem_range_self
  have hm : Measurable (fun p : ℝ × ℝ ↦ F (p.1 + p.2)) :=
    hF.comp (measurable_fst.add measurable_snd)
  simp_rw [Finset.sum_range_succ]
  rw [lintegral_indepFun_hasLaw hT (hξ n) hi' hm,
    lintegral_indepFun_hasLaw hT (hξ n) hi' (measurable_lintegral_Ioc_add hF)]
  exact lintegral_congr fun ω ↦ lintegral_arrival_eq_lintegral_Ioc hF (T ω)

/-- Mean sum over the arrival times of a Poisson process of rate one,
constructed by summing independent exponential random variables. -/
theorem lintegral_tsum_exp_arrivals (hi : iIndepFun ξ P)
    (hξ : ∀ n, HasLaw (ξ n) (expMeasure 1) P) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, ∑' n : ℕ, F (∑ k ∈ Finset.range (n + 1), ξ k ω) ∂P) =
      ∫⁻ u in Ioi 0, F u := by
  let T := fun (n : ℕ) ω ↦ ∑ k ∈ Finset.range n, ξ k ω
  have hT (n : ℕ) : AEMeasurable (T n) P :=
    Finset.aemeasurable_fun_sum _ (fun i _ ↦ (hξ i).aemeasurable)
  have hF' (n : ℕ) : AEMeasurable (fun ω ↦ F (T (n+1) ω)) P :=
    hF.comp_aemeasurable (hT _)
  have hm (n : ℕ) :
      AEMeasurable (fun ω ↦ ∫⁻ u in Ioc (T n ω) (T (n+1) ω), F u) P := by
    simp_rw [T, Finset.sum_range_succ]
    exact (measurable_lintegral_Ioc_add hF).comp_aemeasurable
      ((hT n).prodMk (hξ n).aemeasurable)
  rw [lintegral_tsum hF']
  simp_rw [T, lintegral_arrival_step hi hξ hF]
  rw [← lintegral_tsum hm]
  have hpos : ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < ξ n ω :=
    ae_all_iff.mpr fun n ↦ ae_pos_of_hasLaw_expMeasure (hξ n)
  refine (lintegral_congr_ae (g := fun _ ↦ ∫⁻ u in Ioi 0, F u) ?_).trans (by simp)
  filter_upwards [hpos, ae_tendsto_sum_expMeasure_one_atTop hi hξ] with ω hω hlim
  let S := fun n ↦ T n ω
  have hmono : Monotone S := monotone_nat_of_le_succ fun n ↦ by
    simp only [S, T, Finset.sum_range_succ]
    exact le_add_of_nonneg_right (hω n).le
  have hub : ¬ BddAbove (range S) := by
    rintro ⟨b, hb⟩
    obtain ⟨n, hn⟩ := (hlim.eventually (eventually_gt_atTop b)).exists
    exact hn.not_ge (hb (mem_range_self n))
  have hu := iUnion_Ioc_map_succ_eq_Ioi (fun n ↦ hmono (bot_le : ⊥ ≤ n)) hub
  have hz : S ⊥ = 0 := by simp [S, T]
  rw [hz] at hu
  exact (lintegral_iUnion (fun i ↦ measurableSet_Ioc)
    hmono.pairwise_disjoint_on_Ioc_succ F).symm.trans (by rw [hu])

end NonlinearVRJP
