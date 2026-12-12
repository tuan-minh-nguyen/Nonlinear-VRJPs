/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Nonconvergence.JumpMeasurable
public import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# A bound on the jump at a stopping time

For condition (v) of Proposition 4.1 in `paper/main.tex`, lines 646–650,
we test the conditional inequality on a stopping time which is finite
precisely when the squared jump lies in a prescribed bounded interval.
We compare its lower endpoint with the bound known at time s. We require
the conditional inequality only on Γ. Since it is measurable at s, we
can apply it wherever the conditional probability of Γ at s is positive,
up to a null set.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal

namespace NonlinearVRJP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The event where the conditional probability of Γ given m is positive. -/
@[expose] noncomputable def observationSupport (P : Measure Ω) (m : MeasurableSpace Ω)
    (Γ : Set Ω) : Set Ω :=
  {ω | 0 < P[Γ.indicator (fun _ ↦ (1 : ℝ)) | m] ω}

/-- At the time of observation we can decide the positivity of the
conditional probability of Γ. -/
theorem measurableSet_observationSupport (P : Measure Ω) (m : MeasurableSpace Ω)
    (Γ : Set Ω) : MeasurableSet[m] (observationSupport (mΩ := mΩ) P m Γ) :=
  measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable

variable [IsProbabilityMeasure P]

/-- Every event observable in m that holds almost surely on Γ also holds
almost surely wherever the conditional probability of Γ is positive. -/
theorem ae_mem_of_mem_observationSupport {m : MeasurableSpace Ω}
    {Γ A : Set Ω} (hΓ : MeasurableSet[mΩ] Γ) (hA : MeasurableSet[m] A)
    (h : ∀ᵐ ω ∂P, ω ∈ Γ → ω ∈ A) :
    ∀ᵐ ω ∂P, ω ∈ observationSupport (mΩ := mΩ) P m Γ → ω ∈ A := by
  let F := Γ.indicator (fun _ ↦ (1 : ℝ))
  have hi : Integrable F P := (integrable_const _).indicator hΓ
  have hz : A.indicator F =ᵐ[P] F := by
    filter_upwards [h] with ω hω
    by_cases ha : ω ∈ A
    · exact indicator_of_mem ha _
    · rw [indicator_of_notMem ha, show F ω = 0 from indicator_of_notMem (mt hω ha) _]
  have he := (condExp_indicator hi hA).symm.trans (condExp_congr_ae hz)
  filter_upwards [he] with ω hω
  intro hp
  by_contra ha
  rw [indicator_of_notMem ha] at hω
  exact (show 0 < P[F | m] ω from hp).ne hω

/-- Almost surely on Γ the conditional probability of Γ is positive. -/
theorem ae_mem_observationSupport {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {Γ : Set Ω} (hΓ : MeasurableSet[mΩ] Γ) :
    ∀ᵐ ω ∂P, ω ∈ Γ → ω ∈ observationSupport (mΩ := mΩ) P m Γ := by
  let F := Γ.indicator (fun _ ↦ (1 : ℝ))
  let B := (observationSupport (mΩ := mΩ) P m Γ)ᶜ
  have hB : MeasurableSet[m] B := (measurableSet_observationSupport (mΩ := mΩ) P m Γ).compl
  have hi : Integrable F P := (integrable_const _).indicator hΓ
  have hp : 0 ≤ F := by
    intro ω
    by_cases h : ω ∈ Γ <;> simp [F, h]
  have hz : (∫ ω in B, F ω ∂P) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hp)
    rw [← setIntegral_condExp hm hi hB]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem (hm _ hB)] with ω hω
    exact le_of_not_gt hω
  have he := (integral_eq_zero_iff_of_nonneg hp hi.integrableOn).mp hz
  filter_upwards [(ae_restrict_iff' (hm _ hB)).mp he] with ω hω
  intro hw
  by_contra hn
  simpa [F, hw] using hω hn

private theorem ae_not_mem_of_condExp_bound {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {U : Set Ω} (hU : MeasurableSet[m] U)
    {σ J : Ω → ℝ} (hσ : Measurable[m] σ) (hJ : Measurable[mΩ] J)
    (hpos : ∀ ω, 0 ≤ J ω) {a N : ℝ} {A : Set Ω} (hA : MeasurableSet[mΩ] A)
    (hb : ∀ ω ∈ A, a < J ω ∧ J ω ≤ N)
    (he : ∀ᵐ ω ∂P, ω ∈ U →
      P[A.indicator J | m] ω ≤ σ ω * P[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω) :
    ∀ᵐ ω ∂P, ω ∈ U → σ ω ≤ a → ω ∉ A := by
  let B := U ∩ {ω | σ ω ≤ a}
  let X := A.indicator J
  let Y := A.indicator (fun _ ↦ (1 : ℝ))
  have hB : MeasurableSet[m] B := hU.inter (measurableSet_le hσ measurable_const)
  have hx : Integrable X P := by
    refine Integrable.of_bound (hJ.indicator hA).aestronglyMeasurable |N| ?_
    refine ae_of_all _ fun ω ↦ ?_
    unfold X
    by_cases h : ω ∈ A
    · rw [indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg (hpos ω)]
      exact (hb ω h).2.trans (le_abs_self _)
    · rw [indicator_of_notMem h, norm_zero]
      exact abs_nonneg _
  have hy : Integrable Y P := (integrable_const _).indicator hA
  have hle : (∫ ω in B, X ω ∂P) ≤ a * (∫ ω in B, Y ω ∂P) := by
    rw [← setIntegral_condExp hm hx hB, ← setIntegral_condExp hm hy hB, ← integral_const_mul]
    have hp : 0 ≤ᵐ[P] P[Y | m] := condExp_nonneg (ae_of_all _ fun ω ↦ by
      change 0 ≤ Y ω
      by_cases h : ω ∈ A <;> simp [Y, h])
    refine integral_mono_ae integrable_condExp.integrableOn
      (integrable_condExp.const_mul a).integrableOn ?_
    filter_upwards [ae_restrict_mem (hm _ hB), ae_restrict_of_ae he,
      ae_restrict_of_ae hp] with ω hω hs hp'
    exact (hs hω.1).trans (mul_le_mul_of_nonneg_right hω.2 hp')
  let F := fun ω ↦ X ω - a * Y ω
  have hf : Integrable F P := hx.sub (hy.const_mul _)
  have hp : 0 ≤ F := by
    intro ω
    change 0 ≤ X ω - a * Y ω
    by_cases h : ω ∈ A
    · simp only [X, Y, indicator_of_mem h, mul_one]
      exact sub_nonneg.mpr (hb ω h).1.le
    · simp [X, Y, h]
  have hz : (∫ ω in B, F ω ∂P) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hp)
    dsimp only [F]
    rw [integral_sub hx.integrableOn (hy.const_mul _).integrableOn, integral_const_mul]
    exact sub_nonpos.mpr hle
  have hz' := (integral_eq_zero_iff_of_nonneg hp hf.integrableOn).mp hz
  filter_upwards [(ae_restrict_iff' (hm _ hB)).mp hz'] with ω hω
  intro hU' ha hw
  have hgt := (hb ω hw).1
  exact (sub_pos.mpr hgt).ne' (by simpa only [F, X, Y, indicator_of_mem hw, mul_one, Pi.zero_apply]
    using (hω ⟨hU', ha⟩))

variable {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ} {s : ℝ≥0}
  {S : Ω → ℝ≥0}

/-- For each finite stopping time S after s we bound the squared jump at S
by σ, known at s, on the event where the conditional probability of Γ is
positive. The exceptional null set may depend on s and S. -/
theorem ae_sq_jump_le_of_condExp [ℱ.IsComplete P]
    {Γ : Set Ω} (hΓ : MeasurableSet Γ)
    (hM : StronglyAdapted ℱ M) (hp : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ M t ω))
    (hσ : Measurable[ℱ s] σ)
    (hjump : ∀ T : Ω → WithTop ℝ≥0, IsStoppingTime ℱ T →
      (∀ᵐ ω ∂P, (s : WithTop ℝ≥0) ≤ T ω) →
      let A := {ω | T ω < ⊤}
      let d := fun ω ↦ jumpAt (fun u ↦ M u.toNNReal ω) ((T ω).untopD 0 : ℝ≥0)
      ∀ᵐ ω ∂P, ω ∈ Γ → P[A.indicator (fun x ↦ d x ^ 2) | ℱ s] ω ≤
        σ ω * P[A.indicator (fun _ ↦ (1 : ℝ)) | ℱ s] ω)
    (hS : IsStoppingTime ℱ (fun ω ↦ (S ω : WithTop ℝ≥0))) (hs : ∀ ω, s ≤ S ω) :
    ∀ᵐ ω ∂P, ω ∈ observationSupport P (ℱ s) Γ →
      |jumpAt (fun u ↦ M u.toNNReal ω) (S ω)| ^ 2 ≤ σ ω := by
  classical
  let J := fun ω ↦ jumpAt (fun u ↦ M u.toNNReal ω) (S ω) ^ 2
  have hJ : Measurable[hS.measurableSpace] J := measurable_sq_jumpAt_stoppingTime hM hp hS
  have hcut (q : ℚ) (N : ℕ) : ∀ᵐ ω ∂P, ω ∈ observationSupport P (ℱ s) Γ →
      σ ω ≤ q → ω ∉ {w | q < J w ∧ J w ≤ N} := by
    let A := {ω | q < J ω ∧ J ω ≤ N}
    have hA : MeasurableSet[hS.measurableSpace] A :=
      (measurableSet_lt measurable_const hJ).inter (measurableSet_le hJ measurable_const)
    let T := fun ω ↦ if ω ∈ A then (S ω : WithTop ℝ≥0) else ⊤
    have hT : IsStoppingTime ℱ T := by
      intro t
      rw [show {ω | T ω ≤ ↑t} = A ∩ {ω | (S ω : WithTop ℝ≥0) ≤ ↑t} by
        ext ω
        by_cases h : ω ∈ A <;> simp [T, h]
        exact (WithTop.coe_lt_top t).not_ge]
      exact ((hS.measurableSet A).mp hA).2 t
    have hle : ∀ᵐ ω ∂P, (s : WithTop ℝ≥0) ≤ T ω := by
      refine ae_of_all P fun ω ↦ ?_
      by_cases h : ω ∈ A
      · exact (WithTop.coe_le_coe.mpr (hs ω)).trans_eq (ite_eq_left h).symm
      · rw [show T ω = ⊤ by exact ite_eq_right h]
        exact le_top
    have hfinite : {ω | T ω < ⊤} = A := by
      ext ω
      by_cases h : ω ∈ A <;> simp [T, h]
      exact WithTop.coe_lt_top (S ω)
    have he : A.indicator
        (fun ω ↦ jumpAt (fun u ↦ M u.toNNReal ω) ((T ω).untopD 0 : ℝ≥0) ^ 2) =
        A.indicator J := by
      funext ω
      by_cases h : ω ∈ A <;> simp [h, T, J]
      rfl
    have hb := hjump T hT hle
    dsimp only at hb
    rw [hfinite, he] at hb
    refine ae_not_mem_of_condExp_bound (P := P) (ℱ.le s) (measurableSet_observationSupport P (ℱ s) Γ)
      hσ (hJ.mono hS.measurableSpace_le le_rfl) (fun _ ↦ sq_nonneg _)
      (hS.measurableSpace_le _ hA) (N := N) (fun _ h ↦ h) ?_
    refine ae_mem_of_mem_observationSupport (P := P) (m := ℱ s) hΓ (A := {ω |
      P[A.indicator J | ℱ s] ω ≤ σ ω * P[A.indicator (fun _ ↦ (1 : ℝ)) | ℱ s] ω}) ?_ hb
    exact measurableSet_le stronglyMeasurable_condExp.measurable
      (hσ.mul stronglyMeasurable_condExp.measurable)
  filter_upwards [ae_all_iff.mpr fun q ↦ ae_all_iff.mpr (hcut q)] with ω hω
  intro hsup
  rw [sq_abs]
  by_contra! h
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
  obtain ⟨N, hN⟩ := exists_nat_gt (J ω)
  exact hω q N hsup hq.le ⟨hq', hN.le⟩

end NonlinearVRJP
