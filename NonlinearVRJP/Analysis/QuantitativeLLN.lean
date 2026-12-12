/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.LocalTimeStability
import NonlinearVRJP.Analysis.QuantitativeMax
import NonlinearVRJP.Analysis.QuantitativeResidual
import NonlinearVRJP.Construction.Measurability
import Mathlib.Tactic.Ring

/-!
# The second moment estimate in the law of large numbers

For Theorem 1.3 (`paper/main.tex`, lines 2238–2242) we bound the error in
the integral equation simultaneously at all vertices. Applying Grönwall's
inequality, we bound the largest deviation from the deterministic solution
on the entire time interval. We check measurability by restricting the
supremum in time to a countable dense set.
-/

public section

open TopologicalSpace Set MeasureTheory ProbabilityTheory Filter

namespace NonlinearVRJP

variable {V Ω : Type*} [Fintype V] [MeasurableSpace Ω] {T : ℝ}

private theorem integral_max_sup_sq_le [Nonempty V] {P : Measure Ω}
    {F : Ω → ℝ → V → ℝ} {B : Ω → ℝ} {A : ℝ}
    (hT : 0 ≤ T) (hB : Integrable (fun ω ↦ B ω ^ 2) P)
    (hm : ∀ t i, AEMeasurable (fun ω ↦ F ω t i) P)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (F ω) (Icc 0 T))
    (hb : ∀ᵐ ω ∂P, ∀ i, ∀ t ∈ Icc 0 T, |F ω t i| ≤ A * B ω) :
    let Z := fun ω ↦ ⨆ i, ⨆ t : Icc 0 T, |F ω t i| ^ 2
    Integrable Z P ∧ (∫ ω, Z ω ∂P) ≤ A ^ 2 * ∫ ω, B ω ^ 2 ∂P := by
  intro Z
  have : Nonempty (Icc 0 T) := ⟨⟨0, le_rfl, hT⟩⟩
  let d := denseSeq (Icc 0 T)
  let Y := fun ω i (t : Icc 0 T) ↦ |F ω t i| ^ 2
  have hy : ∀ᵐ ω ∂P, ∀ i t, Y ω i t ≤ A ^ 2 * B ω ^ 2 := by
    filter_upwards [hb] with ω hω i t
    rw [← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hω i t t.property) 2
  have hz : AEMeasurable Z P := by
    refine AEMeasurable.iSup fun i ↦ ?_
    have hmd : AEMeasurable (fun ω ↦ ⨆ k, Y ω i (d k)) P :=
      AEMeasurable.iSup fun k ↦
        (continuous_id.abs.measurable.comp_aemeasurable (hm (d k) i)).pow_const (2 : ℕ)
    refine hmd.congr ?_
    filter_upwards [hc, hy] with ω hω h
    have hcont : Continuous (Y ω i) :=
      (((continuous_apply i).comp_continuousOn hω).abs.pow 2).domRestrict
    have hm₁ : BddAbove (range (Y ω i)) := ⟨_, forall_mem_range.mpr (h i)⟩
    have hm₂ : BddAbove (range fun k ↦ Y ω i (d k)) :=
      ⟨_, forall_mem_range.mpr fun _ ↦ h i _⟩
    change (⨆ k, Y ω i (d k)) = ⨆ t, Y ω i t
    refine le_antisymm (ciSup_le fun k ↦ le_ciSup hm₁ (d k)) (ciSup_le fun t ↦ ?_)
    by_contra! hlt
    obtain ⟨k, hk⟩ := (denseRange_denseSeq (Icc 0 T)).exists_mem_open
      (isOpen_lt continuous_const hcont) ⟨t, hlt⟩
    exact (le_ciSup hm₂ k).not_gt hk
  have hle : Z ≤ᵐ[P] (fun ω ↦ A ^ 2 * B ω ^ 2) :=
    hy.mono fun _ h ↦ ciSup_le fun i ↦ ciSup_le (h i)
  have hi := hB.const_mul (A ^ 2)
  have hZ : Integrable Z P := by
    refine hi.mono' hz.aestronglyMeasurable ?_
    filter_upwards [hy, hle] with ω h h'
    have hnn : 0 ≤ Z ω := by
      let i := Classical.arbitrary V
      refine le_ciSup_of_le (f := fun j ↦ ⨆ t, Y ω j t) (Set.finite_range _).bddAbove i ?_
      exact le_ciSup_of_le (f := Y ω i) ⟨_, forall_mem_range.mpr (h i)⟩ (d 0) (sq_nonneg _)
    rwa [Real.norm_of_nonneg hnn]
  exact ⟨hZ, (integral_mono_ae hZ hi hle).trans_eq (integral_const_mul _ _)⟩

variable [Nontrivial V] {G : SimpleGraph V} [G.LocallyFinite] {ϑ : V → ℝ} {α : ℝ}
  (P : Measure Ω) [IsProbabilityMeasure P]

/-- Equation (gff:llnrate) in the proof of Theorem 1.3, line 2241.
We take the maximum over all vertices and the supremum over all times in
`[0,T]`. The same constant works for every real scale at least one. -/
theorem quantitative_localTime_lln (hconn : G.Connected) (hϑ : ∀ v, 0 < ϑ v)
    (hα : 1 < α) (ρ : V) (hT : 0 < T)
    {y : ℝ → V → ℝ} (hy₀ : y 0 = ϑ)
    (hy : ∀ t, 0 ≤ t → HasDerivWithinAt y
      (fun v ↦ y t v ^ α / ∑ u, y t u ^ α) (Ici 0) t) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℝ, 1 ≤ n → ∀ χ : G.Dart → ℕ → Ω → ℝ,
      iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P →
      (∀ e k, HasLaw (χ e k) (expMeasure 1) P) →
      let g := neighborSet_nonempty_of_connected hconn
      let ℓ := fun i ↦ n * ϑ i
      let x := fun ω s v ↦ localTime g (fun u ↦ u ^ α) ℓ ρ (fun e k ↦ χ e k ω) v (n * s) / n
      let Z := fun ω ↦ ⨆ i, ⨆ t : Icc 0 T, |x ω t i - y t i| ^ 2
      Integrable Z P ∧ (∫ ω, Z ω ∂P) ≤ C * n ^ (-(α + 1)) := by
  obtain ⟨D, hD, hd⟩ := exists_fluctuation_second_moment (P := P) hconn hϑ hα hT.le ρ
  obtain ⟨K, hK, hk⟩ := exists_bound_rescaled_residual hconn hϑ hα ρ hT
  obtain ⟨L, hL, hgr⟩ := exists_bound_of_ode_residual hϑ α T
  refine ⟨(L * K) ^ 2 * D, by positivity, ?_⟩
  intro n hn χ hind hlaw g ℓ x Z
  have hn' := zero_lt_one.trans_le hn
  let r := n ^ ((α + 1) / 2)
  have hr : 0 < r := Real.rpow_pos_of_pos hn' _
  obtain ⟨B, hB, hBd, hmax⟩ := hd n hn χ hind hlaw
  have hreg := ae_clock_regular hconn P χ hind hlaw
  have hm (t : ℝ) (i : V) : AEMeasurable (fun ω ↦ x ω t i - y t i) P := by
    obtain ⟨j, hj⟩ := Finite.exists_min ℓ
    have hp : 0 < ℓ j := mul_pos hn' (hϑ j)
    have hw (s : ℝ) (hs : ℓ j ≤ s) : 0 < s ^ α := Real.rpow_pos_of_pos (hp.trans_le hs) _
    have hmono : MonotoneOn (fun s ↦ s ^ α) (Ici (ℓ j)) :=
      fun _ hs _ _ h ↦ Real.rpow_le_rpow (hp.le.trans hs) h (zero_le_one.trans hα.le)
    have hme := aemeasurable_localTime g ρ hw hmono hj (fun e k ↦ (hlaw e k).aemeasurable)
      (hreg.mono fun _ h ↦ h.1) i (aemeasurable_const (b := n * t))
    exact (hme.div_const n).sub aemeasurable_const
  have hc : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ x ω t - y t) (Icc 0 T) := by
    filter_upwards [hreg] with ω hω
    have hx : Continuous (x ω) := (continuous_rescaled_localTime g hϑ α ρ hn' hω.1).1
    exact hx.continuousOn.sub fun t ht ↦ (hy t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hb : ∀ᵐ ω ∂P, ∀ i, ∀ t ∈ Icc 0 T, |x ω t i - y t i| ≤ L * K / r * B ω := by
    filter_upwards [hreg, hmax] with ω hω hm'
    have hres := hk n hn' (fun e k ↦ χ e k ω) hω.1 hω.2 (B ω) hm'.1 hm'.2
    obtain ⟨hx, hbox⟩ := continuous_rescaled_localTime g hϑ α ρ hn' hω.1
    have hxy := hgr y hy₀ hy (x ω) hx.continuousOn
      (fun s hs v ↦ ⟨(hbox s hs.1 v).1, (hbox s hs.1 v).2.trans (add_le_add_right hs.2 _)⟩)
      _ (div_nonneg (mul_nonneg hK.le hm'.1) hr.le) hres
    intro i t ht
    exact (hxy i t ht).trans_eq (by change L * (K * B ω / r) = _; ring)
  obtain ⟨hi, he⟩ := integral_max_sup_sq_le (F := fun ω t ↦ x ω t - y t) hT.le hB hm hc hb
  have hr2 : r ^ 2 = n ^ (α + 1) := by
    unfold r
    rw [← Real.rpow_mul_natCast hn'.le]
    norm_num
  refine ⟨hi, (he.trans (mul_le_mul_of_nonneg_left hBd (sq_nonneg _))).trans_eq ?_⟩
  rw [div_pow, hr2, Real.rpow_neg hn'.le, div_eq_mul_inv]
  ring

end NonlinearVRJP
