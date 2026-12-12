/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Cancellation of the first two terms in the exponential expansion

For the finite-dimensional distributions in Theorem 1.3
(`paper/main.tex`, lines 2286–2292), we consider a real martingale M such that
M² − A is a martingale. We compute the second moment of an increment and
the expectation of the first two terms in the expansion of exp(iM + A/2).
-/

public section

open MeasureTheory Filter
open scoped NNReal

namespace NonlinearVRJP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝒢 : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0} {C : ℝ}

/-- We integrate a martingale increment against a bounded random variable
measurable at the start of the interval. -/
theorem integral_martingale_sub_smul_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {G : Ω → E} {D : ℝ}
    (hM : Martingale M 𝒢 P) (hst : s ≤ t) (hG : StronglyMeasurable[𝒢 s] G)
    (hD : ∀ᵐ ω ∂P, ‖G ω‖ ≤ D) :
    Integrable (fun ω ↦ (M t ω - M s ω) • G ω) P ∧
      (∫ ω, (M t ω - M s ω) • G ω ∂P) = 0 := by
  have h := (hM.integrable t).sub (hM.integrable s)
  have hi := h.smul_bdd D (hG.mono (𝒢.le s)).aestronglyMeasurable hD
  refine ⟨hi, ?_⟩
  have he := condExp_smul_of_aestronglyMeasurable_right h hi hG.aestronglyMeasurable
  have hz : P[(M t - M s) • G | 𝒢 s] =ᵐ[P] fun _ ↦ (0 : E) := by
    filter_upwards [he, condExp_sub (hM.integrable t) (hM.integrable s) (𝒢 s),
      hM.condExp_ae_eq hst, hM.condExp_ae_eq (le_refl s)] with ω h₁ h₂ h₃ h₄
    rw [h₁]
    change P[M t - M s | 𝒢 s] ω • G ω = 0
    rw [h₂, Pi.sub_apply, h₃, h₄, sub_self, zero_smul]
  exact (integral_condExp (f := (M t - M s) • G) (𝒢.le s)).symm.trans
    ((integral_congr_ae hz).trans (integral_zero _ _))

/-- The mean square of the martingale increment equals the mean increment of A. -/
theorem integral_sq_sub_eq_integral_sub (hM : Martingale M 𝒢 P)
    (hA : Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) 𝒢 P)
    (hst : s ≤ t) (hMs : ∀ᵐ ω ∂P, |M s ω| ≤ C) (hMt : ∀ᵐ ω ∂P, |M t ω| ≤ C) :
    (∫ ω, (M t ω - M s ω) ^ 2 ∂P) = ∫ ω, A t ω - A s ω ∂P := by
  let N := fun u ω ↦ M u ω ^ 2 - A u ω
  obtain ⟨hi, he⟩ := integral_martingale_sub_smul_eq_zero hM hst (hM.stronglyMeasurable s)
    (D := C) (by simpa only [Real.norm_eq_abs] using hMs)
  have hn : (∫ ω, N t ω - N s ω ∂P) = 0 := by
    simpa only [smul_eq_mul, mul_one] using
      (integral_martingale_sub_smul_eq_zero hA hst (G := fun _ ↦ (1 : ℝ)) stronglyMeasurable_const
        (D := ‖(1 : ℝ)‖) (Eventually.of_forall fun _ ↦ le_rfl)).2
  have ha (u : ℝ≥0) (hu : ∀ᵐ ω ∂P, |M u ω| ≤ C) : Integrable (A u) P := by
    have hiu := hM.integrable u
    have hsq := hiu.bdd_mul hiu.aestronglyMeasurable (c := C)
      (by simpa only [Real.norm_eq_abs] using hu)
    simpa only [← sq, sub_sub_cancel] using hsq.sub' (hA.integrable u)
  have hN : Integrable (fun ω ↦ N t ω - N s ω) P := (hA.integrable t).sub' (hA.integrable s)
  have id : (fun ω ↦ (M t ω - M s ω) ^ 2) = fun ω ↦
      (N t ω - N s ω) - 2 * ((M t ω - M s ω) • M s ω) + (A t ω - A s ω) := by
    funext ω
    dsimp [N, smul_eq_mul]
    ring
  rw [id, integral_add (hN.sub' (hi.const_mul 2)) ((ha t hMt).sub' (ha s hMs)),
    integral_sub hN (hi.const_mul 2), integral_const_mul, hn, he, mul_zero, sub_zero, zero_add]

variable {F : Ω → ℂ} {B : ℝ}

private lemma exp_correction (hM : Martingale M 𝒢 P)
    (hA : Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) 𝒢 P)
    (hst : s ≤ t) (hMs : ∀ᵐ ω ∂P, |M s ω| ≤ C)
    (hF : StronglyMeasurable[𝒢 s] F) (hB : ∀ᵐ ω ∂P, ‖F ω‖ ≤ B) :
    let R := fun ω ↦ F ω * (((M t ω - M s ω : ℝ) : ℂ) * Complex.I +
      (((A t ω - A s ω : ℝ) : ℂ) - ((M t ω - M s ω : ℝ) : ℂ) ^ 2) / 2)
    Integrable R P ∧ (∫ ω, R ω ∂P) = 0 := by
  intro R
  let N := fun u ω ↦ M u ω ^ 2 - A u ω
  let G := fun ω ↦ F ω * (Complex.I + (M s ω : ℂ))
  have hg : StronglyMeasurable[𝒢 s] G :=
    hF.mul ((Complex.continuous_ofReal.comp_stronglyMeasurable
      (hM.stronglyMeasurable s)).const_add _)
  have hb : ∀ᵐ ω ∂P, ‖G ω‖ ≤ B * (1 + C) := by
    filter_upwards [hMs, hB] with ω hm hf
    dsimp only [G]
    rw [norm_mul]
    refine mul_le_mul hf ((norm_add_le _ _).trans ?_) (norm_nonneg _) ((norm_nonneg _).trans hf)
    rw [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    exact add_le_add le_rfl hm
  obtain ⟨hi, he⟩ := integral_martingale_sub_smul_eq_zero hM hst hg hb
  obtain ⟨hj, hjz⟩ := integral_martingale_sub_smul_eq_zero hA hst hF hB
  have id : R = fun ω ↦ (M t ω - M s ω) • G ω - ((N t ω - N s ω) • F ω) / 2 := by
    funext ω
    dsimp [R, N, G, Complex.real_smul]
    push_cast
    ring
  rw [id]
  refine ⟨hi.sub' (hj.div_const 2), ?_⟩
  rw [integral_sub hi (hj.div_const 2), integral_div, he, hjz, zero_div, sub_zero]

/-- Integrability of the correction at one step of the exponential expansion. -/
theorem integrable_exp_correction (hM : Martingale M 𝒢 P)
    (hA : Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) 𝒢 P)
    (hst : s ≤ t) (hMs : ∀ᵐ ω ∂P, |M s ω| ≤ C)
    (hF : StronglyMeasurable[𝒢 s] F) (hB : ∀ᵐ ω ∂P, ‖F ω‖ ≤ B) :
    Integrable (fun ω ↦ F ω * (((M t ω - M s ω : ℝ) : ℂ) * Complex.I +
      (((A t ω - A s ω : ℝ) : ℂ) - ((M t ω - M s ω : ℝ) : ℂ) ^ 2) / 2)) P :=
  (exp_correction hM hA hst hMs hF hB).1

/-- The correction has mean zero for every bounded weight measurable at time s. -/
theorem integral_exp_correction_eq_zero (hM : Martingale M 𝒢 P)
    (hA : Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) 𝒢 P)
    (hst : s ≤ t) (hMs : ∀ᵐ ω ∂P, |M s ω| ≤ C)
    (hF : StronglyMeasurable[𝒢 s] F) (hB : ∀ᵐ ω ∂P, ‖F ω‖ ≤ B) :
    (∫ ω, F ω * (((M t ω - M s ω : ℝ) : ℂ) * Complex.I +
      (((A t ω - A s ω : ℝ) : ℂ) - ((M t ω - M s ω : ℝ) : ℂ) ^ 2) / 2) ∂P) = 0 :=
  (exp_correction hM hA hst hMs hF hB).2

end NonlinearVRJP
