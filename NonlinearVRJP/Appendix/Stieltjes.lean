/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A Stieltjes integral estimate

For Lemma B.5 (`paper/main.tex`, lines 2474–2515), we bound the Stieltjes
measure of each superlevel set by considering its last point. We then
integrate the bound over the levels. This proof only requires continuity
of f and g and the bound f(r) ≤ f(t) on [s,t].
-/

public section

open MeasureTheory Set Real Filter
open scoped ENNReal

namespace NonlinearVRJP

variable {R : Type*} [LinearOrder R] [TopologicalSpace R] [OrderTopology R] [CompactIccSpace R]
  [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R] [DenselyOrdered R]
  {s t : R} {α η c : ℝ} {f g : R → ℝ} {N : StieltjesFunction R}

private lemma measureReal_ratio_rpow_le (hst : s ≤ t) (hα : 1 < α) (hc : 0 < c)
    (hf : ∀ x ∈ Icc s t, 0 < f x) (hg : ∀ x ∈ Icc s t, 0 < g x)
    (hft : ∀ x ∈ Icc s t, f x ≤ f t)
    (hN : N s = 0) (hNg : ∀ x ∈ Icc s t, N x ≤ c * g x)
    (hcont : ContinuousOn (fun x ↦ (f x / g x) ^ α) (Icc s t))
    {u : ℝ} (hu : 0 < u) :
    (N.measure.restrict (Ioc s t)).real {x | u < (f x / g x) ^ α} ≤
      c * f t * u ^ (-α⁻¹) := by
  let S := {x | x ∈ Icc s t ∧ u ≤ (f x / g x) ^ α}
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le continuousOn_const hcont) (fun _ h ↦ h.1)
  have ht := hf t (right_mem_Icc.mpr hst)
  have hmass : N.measure ({x | u < (f x / g x) ^ α} ∩ Ioc s t) ≤
      ENNReal.ofReal (c * f t * u ^ (-α⁻¹)) := by
    by_cases h : S.Nonempty
    · obtain ⟨r, ⟨hr, hur⟩, hr'⟩ := hS.exists_isGreatest h
      have hr₁ : u ^ α⁻¹ ≤ f r / g r :=
        (Real.rpow_inv_le_iff_of_pos hu.le (div_pos (hf r hr) (hg r hr)).le
          (zero_lt_one.trans hα)).mpr hur
      have hr₂ : g r ≤ f t * u ^ (-α⁻¹) := by
        rw [Real.rpow_neg hu.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
        exact ((le_div_iff₀ (hg r hr)).mp hr₁).trans (hft r hr)
      refine le_trans (measure_mono (t := Ioc s r) ?_) ?_
      · intro x hx
        exact ⟨hx.2.1, hr' ⟨Ioc_subset_Icc_self hx.2, hx.1.le⟩⟩
      · rw [StieltjesFunction.measure_Ioc, hN, sub_zero, mul_assoc]
        exact ENNReal.ofReal_le_ofReal ((hNg r hr).trans (mul_le_mul_of_nonneg_left hr₂ hc.le))
    · have he : {x | u < (f x / g x) ^ α} ∩ Ioc s t = ∅ :=
        eq_empty_of_forall_notMem fun x hx ↦ h ⟨x, Ioc_subset_Icc_self hx.2, hx.1.le⟩
      rw [he, measure_empty]
      exact zero_le
  rw [Measure.real, Measure.restrict_apply' measurableSet_Ioc]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma integral_ratio_level_bound (hα : 1 < α) (hη : 0 < η) (a : ℝ) :
    (∫ u in Ioc 0 (η ^ α), a * u ^ (-α⁻¹)) = a * (α / (α - 1)) * η ^ (α - 1) := by
  have ha : 0 < α := zero_lt_one.trans hα
  have hp : -1 < -α⁻¹ := neg_lt_neg (inv_lt_one_of_one_lt₀ hα)
  rw [integral_const_mul, ← intervalIntegral.integral_of_le (by positivity),
    integral_rpow (Or.inl hp), Real.zero_rpow (by linarith), sub_zero,
    ← Real.rpow_mul hη.le, show α * (-α⁻¹ + 1) = α - 1 by field_simp; ring,
    show -α⁻¹ + 1 = (α - 1) / α by field_simp; ring]
  rw [div_div_eq_mul_div]
  ring

/-- Lemma B.5 with the smaller coefficient α / (α - 1).
We only require that f attain its maximum at the right endpoint. -/
theorem integral_ratio_rpow_le (hst : s ≤ t) (hα : 1 < α) (hη : 0 < η) (hc : 0 < c)
    (hf : ∀ x ∈ Icc s t, 0 < f x) (hg : ∀ x ∈ Icc s t, 0 < g x)
    (hfc : ContinuousOn f (Icc s t)) (hgc : ContinuousOn g (Icc s t))
    (hft : ∀ x ∈ Icc s t, f x ≤ f t)
    (hfg : ∀ x ∈ Icc s t, f x ≤ η * g x)
    (hN : N s = 0) (hNg : ∀ x ∈ Icc s t, N x ≤ c * g x) :
    (∫ x in Ioc s t, (f x / g x) ^ α ∂N.measure) ≤ c * (α / (α - 1)) * η ^ (α - 1) * f t := by
  let H := fun x ↦ (f x / g x) ^ α
  let μ := N.measure.restrict (Ioc s t)
  let D := fun u : ℝ ↦ μ.real {x | u < H x}
  have ha := zero_lt_one.trans hα
  have hcH : ContinuousOn H (Icc s t) :=
    (hfc.div hgc (fun x hx ↦ (hg x hx).ne')).rpow_const (fun _ _ ↦ Or.inr ha.le)
  have hI : Integrable H μ :=
    (hcH.integrableOn_compact isCompact_Icc (μ := N.measure)).mono_set Ioc_subset_Icc_self
  have hpos : 0 ≤ᵐ[μ] H := by
    filter_upwards [ae_restrict_mem (μ := N.measure) (measurableSet_Ioc (a := s) (b := t))] with x hx
    have hy := Ioc_subset_Icc_self hx
    exact Real.rpow_nonneg (div_pos (hf x hy) (hg x hy)).le _
  have hD : ∀ u ∉ Ioc 0 (η ^ α), 0 < u → D u = 0 := by
    intro u hu hpos'
    have hle : η ^ α < u := lt_of_not_ge fun h ↦ hu ⟨hpos', h⟩
    have he : {x | u < H x} ∩ Ioc s t = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      intro x hx
      have hy := Ioc_subset_Icc_self hx.2
      have hx' : f x / g x ≤ η := (div_le_iff₀ (hg x hy)).mpr (hfg x hy)
      exact hle.not_ge (le_trans (le_of_lt hx.1)
        (Real.rpow_le_rpow (div_pos (hf x hy) (hg x hy)).le hx' ha.le))
    unfold D Measure.real μ
    rw [Measure.restrict_apply' measurableSet_Ioc, he, measure_empty, ENNReal.toReal_zero]
  have hcut : (∫ u in Ioi 0, D u) = ∫ u in Ioc 0 (η ^ α), D u := by
    have h : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), u ∉ Ioc 0 (η ^ α) → D u = 0 :=
      (ae_restrict_mem measurableSet_Ioi).mono fun u hu h ↦ hD u h hu
    have hh := setIntegral_eq_integral_of_ae_compl_eq_zero h
    rw [Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self] at hh
    exact hh.symm
  have hp : -1 < -α⁻¹ := neg_lt_neg (inv_lt_one_of_one_lt₀ hα)
  have hi : IntegrableOn (fun u : ℝ ↦ c * f t * u ^ (-α⁻¹)) (Ioc 0 (η ^ α)) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := η ^ α) hp).1.const_mul _
  change (∫ x, H x ∂μ) ≤ _
  rw [hI.integral_eq_integral_meas_lt hpos]
  change (∫ u in Ioi 0, D u) ≤ _
  rw [hcut]
  calc
    _ ≤ ∫ u in Ioc 0 (η ^ α), c * f t * u ^ (-α⁻¹) := by
      refine integral_mono_of_nonneg (Eventually.of_forall (fun _ ↦ measureReal_nonneg)) hi ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact measureReal_ratio_rpow_le hst hα hc hf hg hft hN hNg hcH hu.1
    _ = _ := by rw [integral_ratio_level_bound hα hη]; ring

/-- The bound in Lemma B.5, equation `cluster.integral`, for a nondecreasing f.
We only need continuity and positivity of g. -/
theorem integral_ratio_rpow_le_of_monotone (hst : s ≤ t) (hα : 1 < α) (hη : 0 < η) (hc : 0 < c)
    (hf : ∀ x ∈ Icc s t, 0 < f x) (hg : ∀ x ∈ Icc s t, 0 < g x)
    (hfc : ContinuousOn f (Icc s t)) (hgc : ContinuousOn g (Icc s t))
    (hfm : MonotoneOn f (Icc s t))
    (hfg : ∀ x ∈ Icc s t, f x ≤ η * g x)
    (hN : N s = 0) (hNg : ∀ x ∈ Icc s t, N x ≤ c * g x) :
    (∫ x in Ioc s t, (f x / g x) ^ α ∂N.measure) ≤
      c * (1 + α ^ 2 / (α - 1)) * η ^ (α - 1) * f t := by
  have hcoeff : α / (α - 1) ≤ 1 + α ^ 2 / (α - 1) := by
    have h : 0 < α - 1 := sub_pos.mpr hα
    have hsq : α ≤ α ^ 2 := by nlinarith
    exact (div_le_div_of_nonneg_right hsq h.le).trans (le_add_of_nonneg_left zero_le_one)
  have ht := hf t (right_mem_Icc.mpr hst)
  refine (integral_ratio_rpow_le hst hα hη hc hf hg hfc hgc
    (fun x hx ↦ hfm hx (right_mem_Icc.mpr hst) hx.2) hfg hN hNg).trans ?_
  gcongr

end NonlinearVRJP

