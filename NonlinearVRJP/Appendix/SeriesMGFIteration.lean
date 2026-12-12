/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Appendix.SeriesMGFPair
public import NonlinearVRJP.Appendix.SeriesMGFRenewal
public import NonlinearVRJP.Appendix.WeightedSeries

/-!
# Iteration of the exponential moment identity

For Lemma B.3, `paper/main.tex`, lines 2395–2429, we integrate over each independent pair
of waiting times and marks. Multiplying the exponential of the partial sum by the
moment corresponding to the remaining interval, we keep the expectation constant.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ η : ℕ → Ω → ℝ} {w : ℝ → ℝ} {c r y b : ℝ}

private theorem lintegral_seriesMGF_pair
    (hr : 0 < r) (hw : Measurable w) (hb : 0 < b) (hy : y < b)
    (hwb : ∀ x ∈ Ici c, b ≤ w x) (hwi : IntegrableOn (fun x ↦ 1 / w x) (Ioi c))
    (s t : ℝ) (ht : 0 ≤ t) :
    (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (Real.exp (y * (s + z.2 / w (c + r⁻¹ * (t + z.1)))) *
      seriesMGF w c r y (t + z.1)) ∂(expMeasure 1).prod (expMeasure 1)) =
      ENNReal.ofReal (Real.exp (y * s) * seriesMGF w c r y t) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hF := measurable_seriesMGF hw c r y
  let F := fun u ↦ ENNReal.ofReal (w (c + r⁻¹ * u) / (w (c + r⁻¹ * u) - y) *
    seriesMGF w c r y u)
  have hFm : Measurable F := by unfold F; fun_prop
  rw [lintegral_prod _ (by fun_prop), ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← lintegral_seriesMGF hr hw hb hy hwb hwi ht, ← lintegral_add_expMeasure_one hFm,
    ← lintegral_const_mul _ (show Measurable (fun x ↦ F (t + x)) by fun_prop)]
  refine lintegral_congr_ae ?_
  have hp : ∀ᵐ u ∂expMeasure 1, 0 < u :=
    ae_pos_of_hasLaw_expMeasure (X := id) ⟨measurable_id.aemeasurable, Measure.map_id⟩
  filter_upwards [hp] with u hu
  have hwu : b ≤ w (c + r⁻¹ * (t + u)) :=
    hwb _ (le_add_of_nonneg_right (mul_nonneg (inv_pos.mpr hr).le (add_nonneg ht hu.le)))
  have ha := hb.trans_le hwu
  have hd := hy.trans_le hwu
  simp only [mul_add y s, Real.exp_add, mul_assoc, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_mul_const _ (by fun_prop),
    lintegral_exp_mark ha hd]
  unfold F
  rw [ENNReal.ofReal_mul (div_pos ha (sub_pos.mpr hd)).le]

theorem lintegral_seriesMGF_partial
    (hi : iIndepFun (Sum.elim ξ η) P)
    (hξ : ∀ n, HasLaw (ξ n) (expMeasure 1) P) (hη : ∀ n, HasLaw (η n) (expMeasure 1) P)
    (hr : 0 < r) (hw : Measurable w) (hb : 0 < b) (hy : y < b)
    (hwb : ∀ x ∈ Ici c, b ≤ w x) (hwi : IntegrableOn (fun x ↦ 1 / w x) (Ioi c))
    (n : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (y * ∑ k ∈ Finset.range n, weightedClockTerm ξ η w c r k ω) *
      seriesMGF w c r y (∑ k ∈ Finset.range n, ξ k ω)) ∂P) =
      ENNReal.ofReal (seriesMGF w c r y 0) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  induction n with
  | zero => simp
  | succ n ih =>
    let X := fun ω ↦ (∑ k ∈ Finset.range n, weightedClockTerm ξ η w c r k ω,
      ∑ k ∈ Finset.range n, ξ k ω)
    have hX : AEMeasurable X P := (Finset.aemeasurable_fun_sum _ fun k _ ↦
      aemeasurable_weightedClockTerm hξ hη hw k).prodMk
      (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hξ k).aemeasurable)
    let f := fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦
      ENNReal.ofReal (Real.exp (y * (z.1.1 + z.2.2 / w (c + r⁻¹ * (z.1.2 + z.2.1)))) *
        seriesMGF w c r y (z.1.2 + z.2.1))
    have hF := measurable_seriesMGF hw c r y
    have hf : Measurable f := by unfold f; fun_prop
    have ht (ω) : weightedClockTerm ξ η w c r n ω =
        η n ω / w (c + r⁻¹ * ((∑ k ∈ Finset.range n, ξ k ω) + ξ n ω)) := by
      rw [weightedClockTerm, Finset.sum_range_succ]
    simp only [Finset.sum_range_succ, ht]
    change (∫⁻ ω, f (X ω, (ξ n ω, η n ω)) ∂P) = _
    rw [lintegral_indepFun_hasLaw hX (hasLaw_exp_pair hi hξ hη n)
      (weightedClock_indep_pair hi hξ hη hw c r n) hf, ← ih]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_pos_of_hasLaw_expMeasure (hξ i)] with ω hω
    exact lintegral_seriesMGF_pair hr hw hb hy hwb hwi (X ω).1 (X ω).2
      (Finset.sum_nonneg (s := Finset.range n) fun i _ ↦ (hω i).le)

end NonlinearVRJP
