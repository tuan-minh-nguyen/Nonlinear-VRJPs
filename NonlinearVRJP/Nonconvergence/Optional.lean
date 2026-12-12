/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Nonconvergence.OptionalApproximation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Ring

/-!
# Stopped martingale increments

For Proposition 4.1 (`paper/main.tex`, lines 612–658), we compute the
second moments and the mixed moment of two increments of the martingale M.
We assume that M and its square minus B are martingales, with an almost
sure uniform bound on M and B up to the deterministic horizon T.
-/

public section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace NonlinearVRJP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsComplete P] {M B : ℝ≥0 → Ω → ℝ}
  {S U : Ω → ℝ≥0} {s T : ℝ≥0} {A : Set Ω}

private lemma integral_mul_sub_of_condExp {m : MeasurableSpace Ω} (hle : m ≤ mΩ)
    {V W f : Ω → ℝ} (hV : Integrable V P) (hW : Integrable W P)
    (hE : W =ᵐ[P] P[V | m]) (hA : MeasurableSet[m] A) (hf : Measurable[m] f)
    (hb : ∃ C : ℝ, ∀ᵐ ω ∂P, |f ω| ≤ C) :
    (∫ ω in A, f ω * (V ω - W ω) ∂P) = 0 := by
  obtain ⟨C, hC⟩ := hb
  have hfn : ∀ᵐ ω ∂P, ‖f ω‖ ≤ C := by simpa only [Real.norm_eq_abs] using hC
  have hi := (hf.mono hle le_rfl).stronglyMeasurable.aestronglyMeasurable (μ := P)
  have hiV := hV.bdd_mul hi hfn
  have hiW := hW.bdd_mul hi hfn
  have he : P[f * V | m] =ᵐ[P] f * W :=
    (condExp_mul_of_stronglyMeasurable_left hf.stronglyMeasurable hiV hV).trans
      (EventuallyEq.rfl.mul hE.symm)
  simp_rw [mul_sub]
  rw [integral_sub hiV.integrableOn hiW.integrableOn, sub_eq_zero]
  exact (setIntegral_condExp hle hiV hA).symm.trans (integral_congr_ae (ae_restrict_of_ae he))

private lemma stopped_condExp_of_le (hm : Martingale M ℱ P)
    (hp : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ M t ω))
    (hb : ∃ K : ℝ, ∀ᵐ ω ∂P, ∀ t ≤ T, |M t ω| ≤ K)
    (hS : IsStoppingTime ℱ (fun ω ↦ (S ω : WithTop ℝ≥0)))
    (hU : IsStoppingTime ℱ (fun ω ↦ (U ω : WithTop ℝ≥0)))
    (hsu : ∀ ω, S ω ≤ U ω) (hu : ∀ ω, U ω ≤ T) :
    Integrable (fun ω ↦ M (U ω) ω) P ∧ Integrable (fun ω ↦ M (S ω) ω) P ∧
      (fun ω ↦ M (S ω) ω) =ᵐ[P] P[fun ω ↦ M (U ω) ω | hS.measurableSpace] := by
  have heS := stopped_ae_eq_condExp hm hp hb hS (fun ω ↦ (hsu ω).trans (hu ω))
  have heU := stopped_ae_eq_condExp hm hp hb hU hu
  have hle := hS.measurableSpace_mono hU (fun ω ↦ WithTop.coe_le_coe.mpr (hsu ω))
  exact ⟨integrable_condExp.congr heU.symm, integrable_condExp.congr heS.symm,
    heS.trans ((condExp_condExp_of_le hle hU.measurableSpace_le).symm.trans
      (condExp_congr_ae heU.symm))⟩

private lemma integral_mul_stopped_sub (hm : Martingale M ℱ P)
    (hp : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ M t ω))
    (hb : ∃ K : ℝ, ∀ᵐ ω ∂P, ∀ t ≤ T, |M t ω| ≤ K)
    (hU : IsStoppingTime ℱ (fun ω ↦ (U ω : WithTop ℝ≥0)))
    (hs : ∀ ω, s ≤ U ω) (hu : ∀ ω, U ω ≤ T) (hA : MeasurableSet[ℱ s] A) :
    Integrable (fun ω ↦ M (U ω) ω) P ∧
      ∀ f : Ω → ℝ, Measurable[ℱ s] f → (∃ C : ℝ, ∀ᵐ ω ∂P, |f ω| ≤ C) →
        (∫ ω in A, f ω * (M (U ω) ω - M s ω) ∂P) = 0 := by
  obtain ⟨hi, hi', he⟩ := stopped_condExp_of_le (S := fun _ ↦ s) hm hp hb
    (isStoppingTime_const ℱ s) hU hs hu
  rw [IsStoppingTime.measurableSpace_const] at he
  exact ⟨hi, fun _ hf hf' ↦ integral_mul_sub_of_condExp (ℱ.le s) hi hi' he hA hf hf'⟩

private lemma integral_stopped_square (hm : Martingale M ℱ P)
    (hmb : Martingale (fun t ω ↦ M t ω ^ 2 - B t ω) ℱ P)
    (hp : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ M t ω))
    (hc : ∀ ω, Continuous (fun t ↦ B t ω))
    (hb : ∃ K ≥ (0 : ℝ), ∀ᵐ ω ∂P, ∀ t ≤ T, |M t ω| ≤ K ∧ |B t ω| ≤ K)
    (hU : IsStoppingTime ℱ (fun ω ↦ (U ω : WithTop ℝ≥0)))
    (hs : ∀ ω, s ≤ U ω) (hu : ∀ ω, U ω ≤ T) (hA : MeasurableSet[ℱ s] A) :
    let X := fun ω ↦ M (U ω) ω - M s ω
    Integrable X P ∧ Integrable (fun ω ↦ X ω ^ 2) P ∧ Integrable (fun ω ↦ B (U ω) ω) P ∧
      (∫ ω in A, X ω ∂P) = 0 ∧
      (∫ ω in A, X ω ^ 2 ∂P) = (∫ ω in A, B (U ω) ω - B s ω ∂P) ∧
      ∀ f : Ω → ℝ, Measurable[ℱ s] f → (∃ C : ℝ, ∀ᵐ ω ∂P, |f ω| ≤ C) →
        (∫ ω in A, f ω * X ω ∂P) = 0 := by
  intro X
  let N := fun t ω ↦ M t ω ^ 2 - B t ω
  obtain ⟨K, _, hK⟩ := hb
  obtain ⟨ω₀, _⟩ := hK.exists
  have hsT := (hs ω₀).trans (hu ω₀)
  have hpN : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ N t ω) := by
    filter_upwards [hp] with ω hω
    exact (hω.continuous_comp (continuous_id.pow 2)).sub (hc ω).isCadlag
  have hbN : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ t ≤ T, |N t ω| ≤ C := by
    refine ⟨K * K + K, hK.mono fun ω h t ht ↦ (abs_sub _ _).trans ?_⟩
    rw [sq, abs_mul]
    exact add_le_add (mul_self_le_mul_self (abs_nonneg _) (h t ht).1) (h t ht).2
  obtain ⟨hiN, hzN⟩ := integral_mul_stopped_sub hmb hpN hbN hU hs hu hA
  obtain ⟨hiM, hzM⟩ := integral_mul_stopped_sub hm hp
    ⟨K, hK.mono fun _ h t ht ↦ (h t ht).1⟩ hU hs hu hA
  have hiX : Integrable X P := hiM.sub' (hm.integrable s)
  have hiB (V : Ω → ℝ≥0) (hv : ∀ ω, V ω ≤ T) (hi : Integrable (fun ω ↦ M (V ω) ω) P)
      (hi' : Integrable (fun ω ↦ N (V ω) ω) P) : Integrable (fun ω ↦ B (V ω) ω) P := by
    have hii : Integrable (fun ω ↦ M (V ω) ω ^ 2) P := by
      simp_rw [sq]
      refine hi.bdd_mul hi.aestronglyMeasurable (c := K) ?_
      exact hK.mono fun ω h ↦ by rw [Real.norm_eq_abs]; exact (h _ (hv ω)).1
    simpa only [N, sub_sub_cancel] using hii.sub' hi'
  have hiBU := hiB U hu hiM hiN
  have hiBs := hiB (fun _ ↦ s) (fun _ ↦ hsT) (hm.integrable s) (hmb.integrable s)
  have hms := hK.mono fun _ h ↦ (h _ hsT).1
  have hiMX : Integrable (fun ω ↦ M s ω * X ω) P :=
    hiX.bdd_mul (hm.integrable s).aestronglyMeasurable (c := K)
      (by simpa only [Real.norm_eq_abs] using hms)
  have hiD := (hiN.sub' (hmb.integrable s)).sub' (hiMX.const_mul 2)
  have hiDB := hiBU.sub' hiBs
  have he : (fun ω ↦ X ω ^ 2) = fun ω ↦
      (N (U ω) ω - N s ω) - 2 * (M s ω * X ω) + (B (U ω) ω - B s ω) := by
    funext ω
    dsimp [N, X]
    ring
  have ho : ∃ C : ℝ, ∀ᵐ _ω ∂P, |(1 : ℝ)| ≤ C :=
    ⟨|1|, Eventually.of_forall fun _ ↦ le_rfl⟩
  have hz : (∫ ω in A, N (U ω) ω - N s ω ∂P) = 0 := by
    simpa only [one_mul] using hzN (fun _ ↦ 1) measurable_const ho
  have hmx := hzM (M s) (hm.stronglyMeasurable s).measurable ⟨K, hms⟩
  refine ⟨hiX, by rw [he]; exact hiD.fun_add hiDB, hiBU, ?_, ?_, hzM⟩
  · simpa only [one_mul] using hzM (fun _ ↦ 1) measurable_const ho
  · rw [he, integral_add hiD.integrableOn hiDB.integrableOn,
      integral_sub (hiN.sub' (hmb.integrable s)).integrableOn (hiMX.const_mul 2).integrableOn,
      integral_const_mul, hz, hmx, mul_zero, sub_zero, zero_add]

/-- For Proposition 4.1 (`paper/main.tex`, lines 612–658), we write X and Y
for the increments from time s to the ordered stopping times U and S, with S ≤ U.
On each event A measurable at s, the mixed moment of X and Y equals the
second moment of Y. Both equal the integral of the increment of B up to S. -/
theorem integral_stopped_moments (hm : Martingale M ℱ P)
    (hmb : Martingale (fun t ω ↦ M t ω ^ 2 - B t ω) ℱ P)
    (hp : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ M t ω))
    (hc : ∀ ω, Continuous (fun t ↦ B t ω))
    (hb : ∃ K ≥ (0 : ℝ), ∀ᵐ ω ∂P, ∀ t ≤ T, |M t ω| ≤ K ∧ |B t ω| ≤ K)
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
  obtain ⟨hiX, hiX₂, hiBU, hX, hX₂, _⟩ :=
    integral_stopped_square hm hmb hp hc hb hU (fun ω ↦ (hs ω).trans (hsu ω)) hu hA
  obtain ⟨hiY, hiY₂, hiBS, _, hY₂, hY⟩ := integral_stopped_square hm hmb hp hc hb hS hs ht hA
  refine ⟨hiX, hiY, hiX₂, hiY₂, hiBU, hiBS, hX, hX₂, hY₂, ?_, hY⟩
  obtain ⟨K, _, hK⟩ := hb
  obtain ⟨hiU, hiS, he⟩ := stopped_condExp_of_le hm hp
    ⟨K, hK.mono fun _ h t ht' ↦ (h t ht').1⟩ hS hU hsu hu
  have hle := hS.le_measurableSpace_of_const_le (i := s)
    (fun ω ↦ WithTop.coe_le_coe.mpr (hs ω))
  have hmY : Measurable[hS.measurableSpace] Y :=
    (measurable_stopped_cadlag hm hp hS ht).sub ((hm.stronglyMeasurable s).measurable.mono hle le_rfl)
  have hbY : ∀ᵐ ω ∂P, |Y ω| ≤ K + K := by
    filter_upwards [hK] with ω hω
    exact (abs_sub _ _).trans (add_le_add (hω _ (ht ω)).1 (hω _ ((hs ω).trans (ht ω))).1)
  have hz := integral_mul_sub_of_condExp hS.measurableSpace_le hiU hiS he (hle A hA) hmY
    ⟨K + K, hbY⟩
  have hi := (hiU.sub' hiS).bdd_mul hiY.aestronglyMeasurable (c := K + K)
    (by simpa only [Real.norm_eq_abs] using hbY)
  have hf : (fun ω ↦ X ω * Y ω) = fun ω ↦ Y ω * (M (U ω) ω - M (S ω) ω) + Y ω ^ 2 := by
    funext ω
    dsimp [X, Y]
    ring
  rw [hf, integral_add hi.integrableOn hiY₂.integrableOn, hz, zero_add]
  exact hY₂

end NonlinearVRJP
