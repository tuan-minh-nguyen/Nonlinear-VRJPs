/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Bounds on a conditional probability

For Proposition 2.1 (`paper/main.tex`, lines 99–106 and 296–310), we
pass from estimates on intersections with every event in the observed
σ-algebra to almost sure bounds on the conditional probability. The
weight may be measurable in this σ-algebra only up to a null set.
-/

public section

open MeasureTheory Filter

namespace NonlinearVRJP

/-- We test the two bounds on all events of the conditioning σ-algebra.
The positive parts of the constants correspond to `ENNReal.ofReal`. -/
theorem condExp_indicator_interval_bounds {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {D : Set Ω} (hD : NullMeasurableSet D P) {W : Ω → ℝ}
    (hw : AEStronglyMeasurable[m] W P) (hi : Integrable W P) (hp : 0 ≤ᵐ[P] W)
    {a b : ℝ} (h : ∀ A : Set Ω, MeasurableSet[m] A →
      ENNReal.ofReal a * (∫⁻ ω in A, ENNReal.ofReal (W ω) ∂P) ≤ P (D ∩ A) ∧
      P (D ∩ A) ≤ ENNReal.ofReal b * (∫⁻ ω in A, ENNReal.ofReal (W ω) ∂P)) :
    ∀ᵐ ω ∂P, max a 0 * W ω ≤ (P[D.indicator (fun _ ↦ (1 : ℝ)) | m]) ω ∧
      (P[D.indicator (fun _ ↦ (1 : ℝ)) | m]) ω ≤ max b 0 * W ω := by
  let J := D.indicator (fun _ ↦ (1 : ℝ))
  let U := hw.mk W
  have hJ : Integrable J P := (integrable_const _).indicator₀ hD
  have hU : StronglyMeasurable[m] U := hw.stronglyMeasurable_mk
  have hu : Integrable U (P.trim hm) := (hi.congr hw.ae_eq_mk).trim hm hU
  have he : Integrable (P[J | m]) (P.trim hm) :=
    integrable_condExp.trim hm stronglyMeasurable_condExp
  have hbounds (A : Set Ω) (hA : MeasurableSet[m] A) :
      (∫ ω in A, max a 0 * U ω ∂P.trim hm) ≤ (∫ ω in A, (P[J | m]) ω ∂P.trim hm) ∧
      (∫ ω in A, (P[J | m]) ω ∂P.trim hm) ≤ (∫ ω in A, max b 0 * U ω ∂P.trim hm) := by
    have hDA : NullMeasurableSet D (P.restrict A) := hD.mono Measure.restrict_le_self
    have hW : (∫ ω in A, U ω ∂P) = (∫ ω in A, W ω ∂P) :=
      integral_congr_ae (ae_restrict_of_ae hw.ae_eq_mk.symm)
    have hpA : 0 ≤ᵐ[P.restrict A] W := ae_restrict_of_ae hp
    have hfin : (∫⁻ ω in A, ENNReal.ofReal (W ω) ∂P) ≠ ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn hpA]
      exact ENNReal.ofReal_ne_top
    have h₁ := ENNReal.toReal_mono (measure_ne_top P _) (h A hA).1
    have h₂ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (h A hA).2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal',
      ← integral_eq_lintegral_of_nonneg_ae hpA hi.integrableOn.aestronglyMeasurable] at h₁ h₂
    rw [integral_const_mul, integral_const_mul, ← setIntegral_trim hm hU hA, hW]
    rw [← setIntegral_trim hm stronglyMeasurable_condExp hA, setIntegral_condExp hm hJ hA]
    unfold J
    rw [integral_indicator₀ hDA, Measure.restrict_restrict₀ hDA,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    exact ⟨h₁, h₂⟩
  have h₁ := ae_of_ae_trim hm (ae_le_of_forall_setIntegral_le (hu.const_mul (max a 0)) he
    fun A hA _ ↦ (hbounds A hA).1)
  have h₂ := ae_of_ae_trim hm (ae_le_of_forall_setIntegral_le he (hu.const_mul (max b 0))
    fun A hA _ ↦ (hbounds A hA).2)
  filter_upwards [hw.ae_eq_mk, h₁, h₂] with ω hv ha hb
  rw [hv]
  exact ⟨ha, hb⟩

end NonlinearVRJP
