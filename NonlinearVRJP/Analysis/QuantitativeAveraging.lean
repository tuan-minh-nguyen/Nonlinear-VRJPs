/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.QuantitativeSup
public import NonlinearVRJP.Construction.ClockLaw
import NonlinearVRJP.Analysis.QuantitativeResidual
import NonlinearVRJP.Analysis.QuantitativeMax
import NonlinearVRJP.Analysis.QuantitativeMeasurable
import Mathlib.Tactic.Ring

/-!
# Quantitative averaging for power reinforcement

Lemma 6.1 of `paper/main.tex`, lines 2202–2228. We bound the error in the occupation
integral by the transformed local time differences and apply the maximal inequality.
The estimate holds for all real scales at least one.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

variable {V Ω : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
  {G : SimpleGraph V} [G.LocallyFinite] {ϑ : V → ℝ} {α T : ℝ}
  [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- Lemma 6.1. We take the supremum of the squared absolute error on the whole
time interval. The constant is uniform in the scale and in the clock array. -/
theorem quantitative_averaging (hconn : G.Connected) (hϑ : ∀ v, 0 < ϑ v)
    (hα : 1 < α) (ρ : V) (hT : 0 < T) (f : V → (V → ℝ) → ℝ)
    (hf : ∀ i z, z ∈ {z : V → ℝ | ϑ ≤ z ∧ ∑ v, z v ≤ ∑ v, ϑ v + T} →
      ContDiffAt ℝ 1 (f i) z) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℝ, 1 ≤ n → ∀ χ : G.Dart → ℕ → Ω → ℝ,
      iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P →
      (∀ e k, HasLaw (χ e k) (expMeasure 1) P) →
      let g := neighborSet_nonempty_of_connected hconn
      let ℓ := fun i ↦ n * ϑ i
      let x := fun ω s v ↦ localTime g (fun u ↦ u ^ α) ℓ ρ (fun e k ↦ χ e k ω) v (n * s) / n
      let X := fun ω s ↦ position g (fun u ↦ u ^ α) ℓ ρ (fun e k ↦ χ e k ω) (n * s)
      let F := fun ω s ↦ f (X ω s) (x ω s) - ∑ i, (x ω s i ^ α / ∑ v, x ω s v ^ α) * f i (x ω s)
      let Z := fun ω ↦ ⨆ t : Icc 0 T, |∫ s in (0 : ℝ)..(t : ℝ), F ω s| ^ 2
      Integrable Z P ∧ (∫ ω, Z ω ∂P) ≤ C * n ^ (-(α + 1)) := by
  obtain ⟨D, hD, hd⟩ := exists_fluctuation_second_moment (P := P) hconn hϑ hα hT.le ρ
  obtain ⟨K, hK, hk⟩ := exists_bound_rescaled_residual hconn hϑ hα ρ hT
  obtain ⟨L, hL, hl⟩ := exists_rescaled_averaging_bound hconn hϑ hα ρ hT f hf
  refine ⟨(L * K) ^ 2 * D, by positivity, ?_⟩
  intro n hn χ hind hlaw g ℓ x X F Z
  have hn' := zero_lt_one.trans_le hn
  let r := n ^ ((α + 1) / 2)
  have hr : 0 < r := Real.rpow_pos_of_pos hn' _
  obtain ⟨B, hB, hBd, hmax⟩ := hd n hn χ hind hlaw
  have hb : ∀ᵐ ω ∂P, IntervalIntegrable (F ω) volume 0 T ∧
      ∀ t ∈ Icc 0 T, |∫ s in (0 : ℝ)..t, F ω s| ≤ L * K / r * B ω := by
    filter_upwards [ae_clock_regular hconn P χ hind hlaw, hmax] with ω hω hm
    have h₁ := hk n hn' (fun e k ↦ χ e k ω) hω.1 hω.2 (B ω) hm.1 hm.2
    obtain ⟨h₂, h₃⟩ := hl (fun e k ↦ χ e k ω) hω.1 hω.2 n hn'
    refine ⟨h₂, fun t ht ↦ ?_⟩
    exact (h₃ _ (div_nonneg (mul_nonneg hK.le hm.1) hr.le) h₁ t ht).trans_eq (by
      change L * (K * B ω / r) = _
      ring)
  obtain ⟨hi, he⟩ := integral_sup_primitive_sq_le hT hB
    (aemeasurable_rescaled_average hconn hϑ hα ρ hT f hf n hn' χ hind hlaw) hb
  have hr2 : r ^ 2 = n ^ (α + 1) := by
    unfold r
    rw [← Real.rpow_mul_natCast hn'.le]
    norm_num
  refine ⟨hi, (he.trans (mul_le_mul_of_nonneg_left hBd (sq_nonneg _))).trans_eq ?_⟩
  rw [div_pow, hr2, Real.rpow_neg hn'.le, div_eq_mul_inv]
  ring

/-- Equation (gff:odeapprox) in the proof of Theorem 1.3, line 2239.
We apply Lemma 6.1 to the indicator of a single vertex. -/
theorem quantitative_ode_residual (hconn : G.Connected) (hϑ : ∀ v, 0 < ϑ v)
    (hα : 1 < α) (ρ : V) (hT : 0 < T) (i : V) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℝ, 1 ≤ n → ∀ χ : G.Dart → ℕ → Ω → ℝ,
      iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P →
      (∀ e k, HasLaw (χ e k) (expMeasure 1) P) →
      let g := neighborSet_nonempty_of_connected hconn
      let ℓ := fun j ↦ n * ϑ j
      let x := fun ω s v ↦ localTime g (fun u ↦ u ^ α) ℓ ρ (fun e k ↦ χ e k ω) v (n * s) / n
      let Z := fun ω ↦ ⨆ t : Icc 0 T,
        |x ω t i - ϑ i - ∫ s in (0 : ℝ)..(t : ℝ), x ω s i ^ α / ∑ v, x ω s v ^ α| ^ 2
      Integrable Z P ∧ (∫ ω, Z ω ∂P) ≤ C * n ^ (-(α + 1)) := by
  let f := fun j : V ↦ fun _ : V → ℝ ↦ if j = i then (1 : ℝ) else 0
  obtain ⟨C, hC, h⟩ := quantitative_averaging P hconn hϑ hα ρ hT f
    (fun _ _ _ ↦ contDiffAt_const)
  refine ⟨C, hC, ?_⟩
  intro n hn χ hind hlaw g ℓ x Z
  have hn' := zero_lt_one.trans_le hn
  let X := fun ω s ↦ position g (fun u ↦ u ^ α) ℓ ρ (fun e k ↦ χ e k ω) (n * s)
  let b := fun ω s ↦ if X ω s = i then (1 : ℝ) else 0
  let p := fun ω s ↦ x ω s i ^ α / ∑ v, x ω s v ^ α
  let W := fun ω ↦ ⨆ t : Icc 0 T, |∫ s in (0 : ℝ)..(t : ℝ), b ω s - p ω s| ^ 2
  have hw : Integrable W P ∧ (∫ ω, W ω ∂P) ≤ C * n ^ (-(α + 1)) := by
    simpa [f, W, b, p, X, x, ℓ, g] using h n hn χ hind hlaw
  have he : Z =ᵐ[P] W := by
    filter_upwards [ae_clock_regular hconn P χ hind hlaw] with ω hω
    obtain ⟨hx₀, hx, -⟩ := Provider.rescaled_path_properties hconn hϑ hα ρ hω.1 hω.2 hn' T
    change x ω 0 = ϑ at hx₀
    have hb := rescaled_occupation hconn hϑ hα ρ hω.1 hω.2 hn' hT i
      (f := fun _ ↦ 1) (fun _ _ ↦ continuousAt_const)
    have hbi : IntervalIntegrable (b ω) volume 0 T := hb.2.1
    have hc : Continuous (x ω) := (continuous_rescaled_localTime g hϑ α ρ hn' hω.1).1
    obtain ⟨K, hK⟩ := exists_lipschitzOnWith_normalized_rpow hϑ (fun v ↦ ϑ v + T) α
    have hbox : MapsTo (x ω) (Icc 0 T) (Icc ϑ (fun v ↦ ϑ v + T)) :=
      fun s hs ↦ ⟨fun v ↦ (hx s hs v).1, fun v ↦ (hx s hs v).2⟩
    have hp : ContinuousOn (p ω) (Icc 0 T) :=
      (continuous_apply i).comp_continuousOn (hK.continuousOn.comp hc.continuousOn hbox)
    apply iSup_congr
    intro t
    have heq : x ω t i - x ω 0 i = ∫ s in (0 : ℝ)..(t : ℝ), b ω s := hb.1 t t.2
    have ht : uIcc 0 (t : ℝ) ⊆ uIcc 0 T :=
      uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc t.2)
    rw [intervalIntegral.integral_sub (hbi.mono_set ht)
      ((hp.intervalIntegrable_of_Icc hT.le).mono_set ht), ← heq, hx₀]
  exact ⟨hw.1.congr he.symm, (integral_congr_ae he).trans_le hw.2⟩

end NonlinearVRJP
