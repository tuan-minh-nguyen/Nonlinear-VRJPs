/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Nonconvergence.OptionalApproximation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic.Ring

/-!
# Stopped martingale increments

For Proposition 4.1 (`paper/main.tex`, lines 612–658), we compute the
second moments and the mixed moment of two increments of the martingale M.
We assume that M is square integrable and that M and its square minus B
are martingales. We stop both martingales at times bounded by T.
-/

public section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace NonlinearVRJP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsComplete P] {M B : ℝ≥0 → Ω → ℝ}
  {S U : Ω → ℝ≥0} {s T : ℝ≥0} {A : Set Ω}

private lemma integral_mul_sub_of_condExp {m : MeasurableSpace Ω} (hle : m ≤ mΩ)
    {V W f : Ω → ℝ} (hV : Integrable V P)
    (hE : W =ᵐ[P] P[V | m]) (hA : MeasurableSet[m] A) (hf : Measurable[m] f)
    (hiV : Integrable (f * V) P) (hiW : Integrable (f * W) P) :
    (∫ ω in A, f ω * (V ω - W ω) ∂P) = 0 := by
  have he : P[f * V | m] =ᵐ[P] f * W :=
    (condExp_mul_of_stronglyMeasurable_left hf.stronglyMeasurable hiV hV).trans
      (EventuallyEq.rfl.mul hE.symm)
  simp_rw [mul_sub]
  change (∫ ω in A, (f * V) ω - (f * W) ω ∂P) = 0
  rw [integral_sub hiV.integrableOn hiW.integrableOn, sub_eq_zero]
  exact (setIntegral_condExp hle hiV hA).symm.trans (integral_congr_ae (ae_restrict_of_ae he))

private lemma stopped_condExp_of_le (hm : Martingale M ℱ P)
    (hp : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ M t ω))
    (hS : IsStoppingTime ℱ (fun ω ↦ (S ω : WithTop ℝ≥0)))
    (hU : IsStoppingTime ℱ (fun ω ↦ (U ω : WithTop ℝ≥0)))
    (hsu : ∀ ω, S ω ≤ U ω) (hu : ∀ ω, U ω ≤ T) :
    Integrable (fun ω ↦ M (U ω) ω) P ∧
      (fun ω ↦ M (S ω) ω) =ᵐ[P] P[fun ω ↦ M (U ω) ω | hS.measurableSpace] := by
  have heS := stopped_ae_eq_condExp_of_cadlag hm hp hS (fun ω ↦ (hsu ω).trans (hu ω))
  have heU := stopped_ae_eq_condExp_of_cadlag hm hp hU hu
  have hle := hS.measurableSpace_mono hU (fun ω ↦ WithTop.coe_le_coe.mpr (hsu ω))
  exact ⟨integrable_condExp.congr heU.symm,
    heS.trans ((condExp_condExp_of_le hle hU.measurableSpace_le).symm.trans
      (condExp_congr_ae heU.symm))⟩

private lemma integral_mul_stopped_sub (hm : Martingale M ℱ P)
    (hp : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ M t ω))
    (hU : IsStoppingTime ℱ (fun ω ↦ (U ω : WithTop ℝ≥0)))
    (hs : ∀ ω, s ≤ U ω) (hu : ∀ ω, U ω ≤ T) (hA : MeasurableSet[ℱ s] A) :
    Integrable (fun ω ↦ M (U ω) ω) P ∧
      ∀ f : Ω → ℝ, Measurable[ℱ s] f → Integrable (f * (fun ω ↦ M (U ω) ω)) P →
        Integrable (f * M s) P →
        (∫ ω in A, f ω * (M (U ω) ω - M s ω) ∂P) = 0 := by
  obtain ⟨hi, he⟩ := stopped_condExp_of_le (S := fun _ ↦ s) hm hp
    (isStoppingTime_const ℱ s) hU hs hu
  rw [IsStoppingTime.measurableSpace_const] at he
  exact ⟨hi, fun _ hf ↦ integral_mul_sub_of_condExp (ℱ.le s) hi he hA hf⟩

private lemma integral_stopped_square (hm : Martingale M ℱ P)
    (hmb : Martingale (fun t ω ↦ M t ω ^ 2 - B t ω) ℱ P)
    (hp : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ M t ω))
    (hc : ∀ ω, Continuous (fun t ↦ B t ω))
    (h2 : ∀ t, MemLp (M t) 2 P)
    (hU : IsStoppingTime ℱ (fun ω ↦ (U ω : WithTop ℝ≥0)))
    (hs : ∀ ω, s ≤ U ω) (hu : ∀ ω, U ω ≤ T) (hA : MeasurableSet[ℱ s] A) :
    let X := fun ω ↦ M (U ω) ω - M s ω
    MemLp (fun ω ↦ M (U ω) ω) 2 P ∧
      Integrable X P ∧ Integrable (fun ω ↦ X ω ^ 2) P ∧ Integrable (fun ω ↦ B (U ω) ω) P ∧
      (∫ ω in A, X ω ∂P) = 0 ∧
      (∫ ω in A, X ω ^ 2 ∂P) = (∫ ω in A, B (U ω) ω - B s ω ∂P) ∧
      ∀ f : Ω → ℝ, Measurable[ℱ s] f → (∃ C : ℝ, ∀ᵐ ω ∂P, |f ω| ≤ C) →
        (∫ ω in A, f ω * X ω ∂P) = 0 := by
  intro X
  let N := fun t ω ↦ M t ω ^ 2 - B t ω
  have hpN : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ N t ω) := by
    filter_upwards [hp] with ω hω
    exact (hω.continuous_comp (continuous_id.pow 2)).sub (hc ω).isCadlag
  obtain ⟨hiN, hzN⟩ := integral_mul_stopped_sub hmb hpN hU hs hu hA
  obtain ⟨hiM, hzM⟩ := integral_mul_stopped_sub hm hp hU hs hu hA
  have h2U : MemLp (fun ω ↦ M (U ω) ω) 2 P :=
    (memLp_congr_ae (stopped_ae_eq_condExp_of_cadlag hm hp hU hu)).mpr
      ((h2 T).condExp (by norm_num))
  have hiX : Integrable X P := hiM.sub' (hm.integrable s)
  have hiBU : Integrable (fun ω ↦ B (U ω) ω) P := by
    simpa only [sub_sub_cancel] using h2U.integrable_sq.sub' hiN
  have hiBs : Integrable (B s) P := by
    simpa only [sub_sub_cancel] using (h2 s).integrable_sq.sub' (hmb.integrable s)
  have hiMX : Integrable (fun ω ↦ M s ω * X ω) P :=
    (h2 s).integrable_mul (h2U.sub (h2 s))
  have hiD := (hiN.sub' (hmb.integrable s)).sub' (hiMX.const_mul 2)
  have hiDB := hiBU.sub' hiBs
  have he : (fun ω ↦ X ω ^ 2) = fun ω ↦
      (N (U ω) ω - N s ω) - 2 * (M s ω * X ω) + (B (U ω) ω - B s ω) := by
    funext ω
    dsimp [N, X]
    ring
  have hz : (∫ ω in A, N (U ω) ω - N s ω ∂P) = 0 := by
    simpa only [one_mul] using hzN (fun _ ↦ 1) measurable_const
      (by simpa only [Pi.mul_def, one_mul] using hiN)
      (by simpa only [Pi.mul_def, one_mul] using hmb.integrable s)
  have hmx := hzM (M s) (hm.stronglyMeasurable s).measurable
    ((h2 s).integrable_mul h2U) ((h2 s).integrable_mul (h2 s))
  refine ⟨h2U, hiX, by rw [he]; exact hiD.fun_add hiDB, hiBU, ?_, ?_, ?_⟩
  · simpa only [one_mul] using hzM (fun _ ↦ 1) measurable_const
      (by simpa only [Pi.mul_def, one_mul] using hiM)
      (by simpa only [Pi.mul_def, one_mul] using hm.integrable s)
  · rw [he, integral_add hiD.integrableOn hiDB.integrableOn,
      integral_sub (hiN.sub' (hmb.integrable s)).integrableOn (hiMX.const_mul 2).integrableOn,
      integral_const_mul, hz, hmx, mul_zero, sub_zero, zero_add]
  · rintro f hf ⟨C, hC⟩
    have hf₂ : MemLp f 2 P :=
      MemLp.of_bound (hf.mono (ℱ.le s) le_rfl).aestronglyMeasurable C
        (by simpa only [Real.norm_eq_abs] using hC)
    exact hzM f hf (hf₂.integrable_mul h2U) (hf₂.integrable_mul (h2 s))

/-- For Proposition 4.1 (`paper/main.tex`, lines 612–658), we write X and Y
for the increments from time s to the ordered stopping times U and S, with S ≤ U.
On each event A measurable at s, the mixed moment of X and Y equals the
second moment of Y. Both equal the integral of the increment of B up to S. -/
theorem integral_stopped_moments (hm : Martingale M ℱ P)
    (hmb : Martingale (fun t ω ↦ M t ω ^ 2 - B t ω) ℱ P)
    (hp : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ M t ω))
    (hc : ∀ ω, Continuous (fun t ↦ B t ω))
    (h2 : ∀ t, MemLp (M t) 2 P)
    (hS : IsStoppingTime ℱ (fun ω ↦ (S ω : WithTop ℝ≥0)))
    (hU : IsStoppingTime ℱ (fun ω ↦ (U ω : WithTop ℝ≥0)))
    (hs : ∀ ω, s ≤ S ω) (hsu : ∀ ω, S ω ≤ U ω) (hu : ∀ ω, U ω ≤ T)
    (hA : MeasurableSet[ℱ s] A) :
    let X := fun ω ↦ M (U ω) ω - M s ω
    let Y := fun ω ↦ M (S ω) ω - M s ω
    Integrable X P ∧ Integrable Y P ∧
      Integrable (fun ω ↦ X ω ^ 2) P ∧ Integrable (fun ω ↦ Y ω ^ 2) P ∧
      Integrable (fun ω ↦ B (U ω) ω) P ∧ Integrable (fun ω ↦ B (S ω) ω) P ∧
      (∫ ω in A, X ω ∂P) = 0 ∧
      (∫ ω in A, X ω ^ 2 ∂P) = (∫ ω in A, B (U ω) ω - B s ω ∂P) ∧
      (∫ ω in A, Y ω ^ 2 ∂P) = (∫ ω in A, B (S ω) ω - B s ω ∂P) ∧
      (∫ ω in A, X ω * Y ω ∂P) = (∫ ω in A, B (S ω) ω - B s ω ∂P) ∧
      ∀ f : Ω → ℝ, Measurable[ℱ s] f → (∃ C : ℝ, ∀ᵐ ω ∂P, |f ω| ≤ C) →
        (∫ ω in A, f ω * Y ω ∂P) = 0 := by
  intro X Y
  have ht (ω : Ω) := (hsu ω).trans (hu ω)
  obtain ⟨h2U, hiX, hiX₂, hiBU, hX, hX₂, _⟩ :=
    integral_stopped_square hm hmb hp hc h2 hU (fun ω ↦ (hs ω).trans (hsu ω)) hu hA
  obtain ⟨h2S, hiY, hiY₂, hiBS, _, hY₂, hY⟩ :=
    integral_stopped_square hm hmb hp hc h2 hS hs ht hA
  refine ⟨hiX, hiY, hiX₂, hiY₂, hiBU, hiBS, hX, hX₂, hY₂, ?_, hY⟩
  obtain ⟨hiU, he⟩ := stopped_condExp_of_le hm hp hS hU hsu hu
  have hle := hS.le_measurableSpace_of_const_le (i := s)
    (fun ω ↦ WithTop.coe_le_coe.mpr (hs ω))
  have hmY : Measurable[hS.measurableSpace] Y :=
    (measurable_stopped_cadlag hm hp hS ht).sub ((hm.stronglyMeasurable s).measurable.mono hle le_rfl)
  have h2Y : MemLp Y 2 P := h2S.sub (h2 s)
  have hz := integral_mul_sub_of_condExp hS.measurableSpace_le hiU he (hle A hA) hmY
    (h2Y.integrable_mul h2U) (h2Y.integrable_mul h2S)
  have hi : Integrable (fun ω ↦ Y ω * (M (U ω) ω - M (S ω) ω)) P :=
    h2Y.integrable_mul (h2U.sub h2S)
  have hf : (fun ω ↦ X ω * Y ω) = fun ω ↦ Y ω * (M (U ω) ω - M (S ω) ω) + Y ω ^ 2 := by
    funext ω
    dsimp [X, Y]
    ring
  rw [hf, integral_add hi.integrableOn hiY₂.integrableOn, hz, zero_add]
  exact hY₂

end NonlinearVRJP
