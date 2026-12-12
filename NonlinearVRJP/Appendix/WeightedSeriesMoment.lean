/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Appendix.SeriesMGFIteration
public import NonlinearVRJP.Appendix.ExponentialLimit

/-!
# Exponential moments of the infinite weighted series

For Lemma B.3, `paper/main.tex`, lines 2395–2429, we let the number of arrivals tend to
infinity in the finite expectation identity. We write r for the positive rate and b
for any positive lower bound on the weight over the half-line.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ η : ℕ → Ω → ℝ} {w : ℝ → ℝ} {c r y b : ℝ}

/-- Lemma B.3, exponential moments on the entire interval below the infimum of w. -/
theorem integral_exp_weightedClockTerm (hi : iIndepFun (Sum.elim ξ η) P)
    (hξ : ∀ n, HasLaw (ξ n) (expMeasure 1) P) (hη : ∀ n, HasLaw (η n) (expMeasure 1) P)
    (hr : 0 < r) (hw : Measurable w) (hb : 0 < b) (hy : y < b)
    (hwb : ∀ x ∈ Ici c, b ≤ w x) (hwi : IntegrableOn (fun x ↦ 1 / w x) (Ioi c)) :
    (∫ ω, Real.exp (y * ∑' k, weightedClockTerm ξ η w c r k ω) ∂P) =
      Real.exp (r * y * ∫ x in Ioi c, 1 / (w x - y)) := by
  let S := fun n ω ↦ ∑ k ∈ Finset.range n, weightedClockTerm ξ η w c r k ω
  let T := fun n ω ↦ ∑ k ∈ Finset.range n, ξ k ω
  have hp (x) (hx : x ∈ Ici c) := hb.trans_le (hwb x hx)
  obtain ⟨hs, -⟩ := summable_integral_weightedClockTerm hi hξ hη hr hw hp hwi
  obtain ⟨a, d, ha, hd⟩ := seriesMGF_bounds hr hw hb hy hwb hwi
  have hix : iIndepFun ξ P := hi.precomp (g := Sum.inl) Sum.inl_injective
  rw [← seriesMGF_zero w c hr y]
  refine lintegral_exp_limit (P := P) (S := S) (F := fun n ω ↦ seriesMGF w c r y (T n ω))
    (d := d) ha ?_ ?_ ?_ ?_ ?_ ?_ (lintegral_seriesMGF_partial hi hξ hη hr hw hb hy hwb hwi)
    (seriesMGF_pos _ _ _ _ _)
  · exact fun n ↦ Finset.aemeasurable_fun_sum _ fun k _ ↦ aemeasurable_weightedClockTerm hξ hη hw k
  · exact fun n ↦ (measurable_seriesMGF hw c r y).comp_aemeasurable
      (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hξ k).aemeasurable)
  · filter_upwards [ae_nonneg_weightedClockTerm hξ hη hr hp] with ω hω
    refine ⟨monotone_nat_of_le_succ fun n ↦ ?_, by simp [S]⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
      (fun k _ _ ↦ hω k)
  · exact hs.mono fun _ hω ↦ hω.hasSum.tendsto_sum_nat
  · filter_upwards [ae_all_iff.mpr fun k ↦ ae_pos_of_hasLaw_expMeasure (hξ k)] with ω hω n
    exact hd _ (Finset.sum_nonneg fun k _ ↦ (hω k).le)
  · filter_upwards [ae_tendsto_sum_expMeasure_one_atTop hix hξ] with ω hω
    exact (tendsto_seriesMGF w c r y).comp hω

end NonlinearVRJP
