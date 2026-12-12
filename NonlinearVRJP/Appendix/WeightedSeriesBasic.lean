/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.ClockStrongLaw
import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Probability.IdentDistribIndep

/-!
# Weighted exponential series

For Lemma B.3 (`paper/main.tex`, lines 2395–2429), we number the pairs of
clocks from zero. The first factor in the denominator therefore involves
the partial sum up to and including index zero.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace NonlinearVRJP

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ η : ℕ → Ω → ℝ}

/-- Term of the series of Lemma B.3 with rate r and initial value c. -/
noncomputable def weightedClockTerm (ξ η : ℕ → Ω → ℝ) (w : ℝ → ℝ) (c r : ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  η n ω / w (c + r⁻¹ * ∑ k ∈ Finset.range (n + 1), ξ k ω)

/-- Integration after translation of an exponential random variable of mean one. -/
theorem lintegral_add_expMeasure_one {F : ℝ → ℝ≥0∞} (hF : Measurable F) (t : ℝ) :
    (∫⁻ x, F (t + x) ∂expMeasure 1) =
      ∫⁻ x in Ioi t, F x * ENNReal.ofReal (Real.exp (-(x - t))) := by
  have hm : Measurable (exponentialPDF 1) := (measurable_gammaPDFReal 1 1).ennreal_ofReal
  change (∫⁻ x, F (t + x) ∂volume.withDensity (exponentialPDF 1)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hm (g := fun x ↦ F (t + x)) (hF.comp (measurable_const.add measurable_id)),
    Measure.restrict_congr_set Ioi_ae_eq_Ici, ← lintegral_indicator measurableSet_Ici]
  conv_rhs => rw [← lintegral_add_left_eq_self _ t]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : 0 ≤ x
  · simp [indicator, hx, exponentialPDF_of_nonneg, mul_comm]
  · simp [indicator, hx, exponentialPDF_of_neg (lt_of_not_ge hx)]

/-- The arrival times of independent mean-one exponential variables tend to infinity. -/
theorem ae_tendsto_sum_expMeasure_one_atTop (hi : iIndepFun ξ P)
    (hξ : ∀ n, HasLaw (ξ n) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, ξ k ω) atTop atTop := by
  have hm : ∫ ω, ξ 0 ω ∂P = 1 := (hξ 0).integral_eq.trans integral_id_expMeasure_one
  have h := strong_law_ae_real ξ (integrable_of_integral_eq_one hm)
    (fun _ _ hne ↦ hi.indepFun hne) (fun i ↦ (hξ i).identDistrib (hξ 0))
  rw [hm] at h
  filter_upwards [h] with ω hω
  refine (hω.pos_mul_atTop zero_lt_one tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')

/-- For an independent random variable Y with law ν, we integrate over Y first. -/
theorem lintegral_indepFun_hasLaw [IsProbabilityMeasure P]
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {X : Ω → A} {Y : Ω → B} {ν : Measure B} [SFinite ν]
    (hX : AEMeasurable X P) (hY : HasLaw Y ν P) (hi : IndepFun X Y P)
    {F : A × B → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, F (X ω, Y ω) ∂P) = ∫⁻ ω, ∫⁻ y, F (X ω, y) ∂ν ∂P := by
  have hx : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX.prodMk hY.aemeasurable
  rw [← lintegral_map' hF.aemeasurable hx,
    hi.map_prod_eq_prod_map_map hX hY.aemeasurable, hY.map_eq,
    lintegral_prod _ hF.aemeasurable,
    lintegral_map' (hF.lintegral_prod_right' (ν := ν)).aemeasurable hX]

end NonlinearVRJP
