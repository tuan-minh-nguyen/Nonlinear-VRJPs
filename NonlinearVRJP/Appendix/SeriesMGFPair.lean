/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Appendix.WeightedSeriesBasic
public import NonlinearVRJP.Appendix.SeriesMGF
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp

/-!
# One pair of exponential random variables

For Lemma B.3, `paper/main.tex`, lines 2395–2429, we separate the next pair of
exponential variables from the two partial sums and integrate over the next mark.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ η : ℕ → Ω → ℝ} {w : ℝ → ℝ}

theorem weightedClock_indep_pair (hi : iIndepFun (Sum.elim ξ η) P)
    (hξ : ∀ n, HasLaw (ξ n) (expMeasure 1) P) (hη : ∀ n, HasLaw (η n) (expMeasure 1) P)
    (hw : Measurable w) (c r : ℝ) (n : ℕ) :
    IndepFun (fun ω ↦ (∑ k ∈ Finset.range n, weightedClockTerm ξ η w c r k ω,
      ∑ k ∈ Finset.range n, ξ k ω)) (fun ω ↦ (ξ n ω, η n ω)) P := by
  let S : Finset (ℕ ⊕ ℕ) := (Finset.range n).image Sum.inl ∪ (Finset.range n).image Sum.inr
  let T : Finset (ℕ ⊕ ℕ) := {Sum.inl n, Sum.inr n}
  have hd : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro i hS hT
    rcases (show i = Sum.inl n ∨ i = Sum.inr n by simpa [T] using hT) with rfl | rfl <;>
      simp [S] at hS
  have hm : ∀ i, AEMeasurable (Sum.elim ξ η i) P := by
    rintro (i|i)
    · exact (hξ i).aemeasurable
    exact (hη i).aemeasurable
  let X (x : S → ℝ) (i : ℕ ⊕ ℕ) := if h : i ∈ S then x ⟨i, h⟩ else 0
  have hX (i) : Measurable (fun x ↦ X x i) := by
    by_cases h : i ∈ S
    · simp only [X, dite_eq_left h]
      exact measurable_pi_apply _
    simp only [X, dite_eq_right h]
    exact measurable_const
  let f := fun x : S → ℝ ↦ (∑ k ∈ Finset.range n,
    X x (.inr k) / w (c + r⁻¹ * ∑ j ∈ Finset.range (k + 1), X x (.inl j)),
    ∑ k ∈ Finset.range n, X x (.inl k))
  let g := fun x : T → ℝ ↦ (x ⟨.inl n, by simp [T]⟩, x ⟨.inr n, by simp [T]⟩)
  have hf : Measurable f := by
    unfold f
    refine Measurable.prodMk (Finset.measurable_fun_sum _ fun k _ ↦ (hX _).div (hw.comp ?_))
      (Finset.measurable_fun_sum _ fun j _ ↦ hX _)
    exact measurable_const.add (measurable_const.mul (Finset.measurable_fun_sum _ fun j _ ↦ hX _))
  have hg : Measurable g := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  refine ((hi.indepFun_finset₀ S T hd hm).comp hf hg).congr ?_ (Filter.EventuallyEq.rfl)
  filter_upwards with ω
  let z := fun i : S ↦ Sum.elim ξ η i.val ω
  have hx (j) (hj : j < n) : X z (.inl j) = ξ j ω := by
    simp [X, S, hj, z]
  have hy (j) (hj : j < n) : X z (.inr j) = η j ω := by
    simp [X, S, hj, z]
  change f z = _
  apply Prod.ext <;> dsimp only [f]
  case snd => exact Finset.sum_congr rfl fun j hj ↦ hx j (Finset.mem_range.mp hj)
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn := Finset.mem_range.mp hk
  rw [hy k hkn, weightedClockTerm]
  congr 4
  exact Finset.sum_congr rfl fun j hj ↦ hx j ((Finset.mem_range.mp hj).trans_le hkn)

theorem hasLaw_exp_pair [IsProbabilityMeasure P] (hi : iIndepFun (Sum.elim ξ η) P)
    (hξ : ∀ n, HasLaw (ξ n) (expMeasure 1) P) (hη : ∀ n, HasLaw (η n) (expMeasure 1) P)
    (n : ℕ) : HasLaw (fun ω ↦ (ξ n ω, η n ω)) ((expMeasure 1).prod (expMeasure 1)) P := by
  have hi' : IndepFun (ξ n) (η n) P := hi.indepFun (show Sum.inl n ≠ Sum.inr n by simp)
  refine ⟨(hξ n).aemeasurable.prodMk (hη n).aemeasurable, ?_⟩
  rw [hi'.map_prod_eq_prod_map_map (hξ n).aemeasurable (hη n).aemeasurable,
    (hξ n).map_eq, (hη n).map_eq]

theorem lintegral_exp_mark {a y : ℝ} (ha : 0 < a) (hy : y < a) :
    (∫⁻ u, ENNReal.ofReal (Real.exp (y * (u / a))) ∂expMeasure 1) =
      ENNReal.ofReal (a / (a - y)) := by
  have h : y / a - 1 < 0 := sub_neg.mpr ((div_lt_one ha).mpr hy)
  have he := lintegral_add_expMeasure_one
    (F := fun u ↦ ENNReal.ofReal (Real.exp (y * (u / a)))) (by fun_prop) 0
  simp only [zero_add, sub_zero] at he
  rw [he]
  calc
    _ = ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp ((y / a - 1) * u)) := by
      refine lintegral_congr fun u ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi h 0)
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), integral_exp_mul_Ioi h,
        mul_zero, Real.exp_zero]
      congr 1
      rw [div_sub_one ha.ne', div_div_eq_mul_div, ← neg_sub a y, div_neg]
      ring

end NonlinearVRJP
