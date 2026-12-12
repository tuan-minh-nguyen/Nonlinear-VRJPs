/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Appendix.WeightedSeriesOccupation
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Mean and almost sure convergence of the weighted exponential series

For Lemma B.3 (`paper/main.tex`, lines 2395–2414), we assume that w is Borel measurable
and positive on [c,∞). We first integrate each mark using its independence from the
arrival time. We then sum over the arrivals and change variables from time t to
c + t / r, where r is the rate.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace NonlinearVRJP

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ η : ℕ → Ω → ℝ} {w : ℝ → ℝ} {c r : ℝ}

/-- The term with index n is measurable up to a null set. -/
theorem aemeasurable_weightedClockTerm (hξ : ∀ n, HasLaw (ξ n) (expMeasure 1) P)
    (hη : ∀ n, HasLaw (η n) (expMeasure 1) P) (hw : Measurable w) (n : ℕ) :
    AEMeasurable (weightedClockTerm ξ η w c r n) P :=
  (hη n).aemeasurable.div (hw.comp_aemeasurable
    (aemeasurable_const.add (aemeasurable_const.mul
      (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hξ i).aemeasurable))))

/-- All terms are nonnegative almost surely. -/
theorem ae_nonneg_weightedClockTerm (hξ : ∀ n, HasLaw (ξ n) (expMeasure 1) P)
    (hη : ∀ n, HasLaw (η n) (expMeasure 1) P) (hr : 0 < r)
    (hwpos : ∀ x ∈ Ici c, 0 < w x) :
    ∀ᵐ ω ∂P, ∀ n, 0 ≤ weightedClockTerm ξ η w c r n ω := by
  have h1 : ∀ᵐ ω ∂P, ∀ n, 0 < ξ n ω :=
    ae_all_iff.mpr fun n ↦ ae_pos_of_hasLaw_expMeasure (hξ n)
  have h2 : ∀ᵐ ω ∂P, ∀ n, 0 < η n ω :=
    ae_all_iff.mpr fun n ↦ ae_pos_of_hasLaw_expMeasure (hη n)
  filter_upwards [h1, h2] with ω hξ' hη' n
  exact (div_pos (hη' n) (hwpos _ (le_add_of_nonneg_right
    (mul_nonneg (inv_nonneg.mpr hr.le) (Finset.sum_nonneg fun i _ ↦ (hξ' i).le))))).le

private lemma lintegral_Ioi_comp_add_inv_mul {F : ℝ → ℝ≥0∞} (hF : Measurable F)
    (c : ℝ) (hr : 0 < r) :
    (∫⁻ u in Ioi 0, F (c + r⁻¹ * u)) = ENNReal.ofReal r * ∫⁻ x in Ioi c, F x := by
  let G := (Ioi c).indicator F
  have hm : Measurable (fun v ↦ G (c + v)) :=
    (hF.indicator measurableSet_Ioi).comp (measurable_const.add measurable_id)
  calc
    _ = ∫⁻ u : ℝ, G (c + r⁻¹ * u) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun u ↦ ?_
      simp [G, indicator, mul_pos_iff_of_pos_left (inv_pos.mpr hr)]
    _ = _ := by
      rw [← lintegral_map hm (show Measurable (fun u ↦ r⁻¹ * u) from
        measurable_const.mul measurable_id), Real.map_volume_mul_left (inv_ne_zero hr.ne'),
        inv_inv, abs_of_pos hr, lintegral_smul_measure, smul_eq_mul,
        lintegral_add_left_eq_self G c, lintegral_indicator measurableSet_Ioi]

private lemma indepFun_sum_mark
    (hind : iIndepFun (Sum.elim ξ η) P)
    (hξ : ∀ n, HasLaw (ξ n) (expMeasure 1) P) (hη : ∀ n, HasLaw (η n) (expMeasure 1) P)
    (n : ℕ) : IndepFun (fun ω ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω) (η n) P := by
  have hm : ∀ i, AEMeasurable (Sum.elim ξ η i) P := by
    rintro (k | k)
    · exact (hξ k).aemeasurable
    · exact (hη k).aemeasurable
  have hi := hind.indepFun_finsetSum_of_notMem₀ hm
    (s := (Finset.range (n+1)).image Sum.inl) (i := Sum.inr n) (by simp)
  rw [Finset.sum_image Sum.inl_injective.injOn] at hi
  simpa only [← Finset.sum_apply, Sum.elim_inl, Sum.elim_inr] using hi

variable [IsProbabilityMeasure P]

/-- Mean of the nonnegative series, including the case of infinite mean. -/
theorem lintegral_tsum_weightedClockTerm
    (hind : iIndepFun (Sum.elim ξ η) P)
    (hξ : ∀ n, HasLaw (ξ n) (expMeasure 1) P) (hη : ∀ n, HasLaw (η n) (expMeasure 1) P)
    (hr : 0 < r) (hw : Measurable w) :
    (∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (weightedClockTerm ξ η w c r n ω) ∂P) =
      ENNReal.ofReal r * ∫⁻ x in Ioi c, ENNReal.ofReal (1 / w x) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hp : ∀ᵐ x ∂expMeasure 1, 0 < x := ae_pos_of_hasLaw_expMeasure HasLaw.id
  have hmean : (∫⁻ x, ENNReal.ofReal x ∂expMeasure 1) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_of_integral_eq_one integral_id_expMeasure_one)
      (hp.mono fun x hx ↦ hx.le), integral_id_expMeasure_one, ENNReal.ofReal_one]
  let T := fun (n : ℕ) ω ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω
  let F := fun t ↦ ENNReal.ofReal (1 / w (c + r⁻¹ * t))
  have hF : Measurable F :=
    (measurable_const.div (hw.comp (measurable_const.add
      (measurable_const.mul measurable_id)))).ennreal_ofReal
  have hT (n : ℕ) : AEMeasurable (T n) P :=
    Finset.aemeasurable_fun_sum _ (fun i _ ↦ (hξ i).aemeasurable)
  have hi : iIndepFun ξ P := hind.precomp (g := Sum.inl) Sum.inl_injective
  have hm (n : ℕ) :
      AEMeasurable (fun ω ↦ ENNReal.ofReal (weightedClockTerm ξ η w c r n ω)) P :=
    (aemeasurable_weightedClockTerm hξ hη hw n).ennreal_ofReal
  have hF' (n : ℕ) : AEMeasurable (fun ω ↦ F (T n ω)) P := hF.comp_aemeasurable (hT n)
  calc
    _ = ∫⁻ ω, ∑' n : ℕ, F (T n ω) ∂P := by
      rw [lintegral_tsum hm, lintegral_tsum hF']
      refine tsum_congr fun n ↦ ?_
      have hm' : Measurable (fun p : ℝ × ℝ ↦ F p.1 * ENNReal.ofReal p.2) :=
        (hF.comp measurable_fst).mul measurable_snd.ennreal_ofReal
      calc
        _ = ∫⁻ ω, F (T n ω) * ENNReal.ofReal (η n ω) ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_pos_of_hasLaw_expMeasure (hη n)] with ω hω
          simp only [weightedClockTerm, F, T]
          rw [← ENNReal.ofReal_mul' hω.le, div_mul_eq_mul_div, one_mul]
        _ = _ := by
          rw [lintegral_indepFun_hasLaw (hT n) (hη n) (indepFun_sum_mark hind hξ hη n) hm']
          exact lintegral_congr fun ω ↦ by
            change (∫⁻ y, F (T n ω) * ENNReal.ofReal y ∂expMeasure 1) = _
            rw [lintegral_const_mul _ (f := ENNReal.ofReal) measurable_id.ennreal_ofReal,
              hmean, mul_one]
    _ = ∫⁻ t in Ioi 0, F t := lintegral_tsum_exp_arrivals hi hξ hF
    _ = _ := lintegral_Ioi_comp_add_inv_mul ((measurable_const.div hw).ennreal_ofReal) c hr

/-- Lemma B.3, almost sure summability and expectation (`paper/main.tex`, lines 2395–2414).
For these assertions we only need positivity of w on [c,∞) and integrability of 1/w. -/
theorem summable_integral_weightedClockTerm
    (hind : iIndepFun (Sum.elim ξ η) P)
    (hξ : ∀ n, HasLaw (ξ n) (expMeasure 1) P) (hη : ∀ n, HasLaw (η n) (expMeasure 1) P)
    (hr : 0 < r) (hw : Measurable w) (hwpos : ∀ x ∈ Ici c, 0 < w x)
    (hwi : IntegrableOn (fun x ↦ 1 / w x) (Ioi c)) :
    (∀ᵐ ω ∂P, Summable (fun n ↦ weightedClockTerm ξ η w c r n ω)) ∧
      Integrable (fun ω ↦ ∑' n, weightedClockTerm ξ η w c r n ω) P ∧
      (∫ ω, ∑' n, weightedClockTerm ξ η w c r n ω ∂P) = r * ∫ x in Ioi c, 1 / w x := by
  let X := weightedClockTerm ξ η w c r
  let Y := fun ω ↦ ∑' n, ENNReal.ofReal (X n ω)
  have hm : AEMeasurable Y P :=
    AEMeasurable.tsum fun n ↦ (aemeasurable_weightedClockTerm hξ hη hw n).ennreal_ofReal
  have hw0 : 0 ≤ᵐ[volume.restrict (Ioi c)] (fun x ↦ 1 / w x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (one_div_pos.mpr (hwpos x (Ioi_subset_Ici_self hx))).le
  have hi : (∫⁻ ω, Y ω ∂P) = ENNReal.ofReal (r * ∫ x in Ioi c, 1 / w x) := by
    rw [ENNReal.ofReal_mul hr.le, ofReal_integral_eq_lintegral_ofReal hwi hw0]
    exact lintegral_tsum_weightedClockTerm hind hξ hη hr hw
  have hfin : (∫⁻ ω, Y ω ∂P) ≠ ⊤ := hi ▸ ENNReal.ofReal_ne_top
  have hae := ae_lt_top' hm hfin
  have hp := ae_nonneg_weightedClockTerm hξ hη hr hwpos
  have hs : ∀ᵐ ω ∂P, Summable (fun n ↦ X n ω) := by
    filter_upwards [hae, hp] with ω hω hpos
    refine (ENNReal.summable_toReal (f := fun n ↦ ENNReal.ofReal (X n ω)) hω.ne).congr ?_
    intro n
    exact ENNReal.toReal_ofReal (hpos n)
  have he : (fun ω ↦ (Y ω).toReal) =ᵐ[P] (fun ω ↦ ∑' n, X n ω) := by
    filter_upwards [hs, hp] with ω hω hpos
    unfold Y
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hpos n) hω,
      ENNReal.toReal_ofReal (tsum_nonneg (fun n ↦ hpos n))]
  refine ⟨hs, (integrable_toReal_of_lintegral_ne_top hm hfin).congr he, ?_⟩
  refine (integral_congr_ae he.symm).trans ?_
  rw [integral_toReal hm hae, hi, ENNReal.toReal_ofReal
    (mul_nonneg hr.le (integral_nonneg_of_ae hw0))]

end NonlinearVRJP
