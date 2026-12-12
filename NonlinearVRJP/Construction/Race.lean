/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.RaceShift
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# First jump and residual clocks

In Lemma B.6 (`paper/main.tex`, lines 2517–2540) we fix an index j and
consider the event on which its scaled clock rings strictly before all
the others. We prove the joint law of its ringing time and all residual
clocks on this event for arbitrary Borel sets.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NonlinearVRJP

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Dividing a mean-one exponential clock by a rate r. -/
theorem hasLaw_expMeasure_div {X : Ω → ℝ} (hX : HasLaw X (expMeasure 1) P)
    {r : ℝ} (hr : 0 < r) : HasLaw (fun ω ↦ X ω / r) (expMeasure r) P := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hm := hX.aemeasurable.div_const r
  refine ⟨hm, Measure.ext_of_Iic _ _ fun t ↦ ?_⟩
  have he : (fun ω ↦ X ω / r) ⁻¹' Iic t = {ω | X ω ≤ r * t} := by
    ext ω
    simp only [mem_preimage, mem_Iic, div_le_iff₀ hr, mul_comm t, mem_ofPred_eq]
  rw [Measure.map_apply_of_aemeasurable hm measurableSet_Iic, he,
    hX.measure_eq (p := fun x ↦ x ≤ r * t) measurableSet_Iic]
  change expMeasure 1 (Iic _) = _
  rw [← ofReal_cdf, ← ofReal_cdf, cdf_expMeasure_eq zero_lt_one, cdf_expMeasure_eq hr,
    one_mul]
  simp only [mul_nonneg_iff_of_pos_left hr]

private theorem integral_survival_expMeasure {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (∫⁻ t in A, ENNReal.ofReal (Real.exp (-(b*t))) ∂expMeasure r) =
      ENNReal.ofReal (r / (r+b)) * expMeasure (r+b) A := by
  have h : 0 < r + b := add_pos_of_pos_of_nonneg hr hb
  have hm (s : ℝ) : Measurable (exponentialPDF s) :=
    (measurable_exponentialPDFReal s).ennreal_ofReal
  change (∫⁻ t in A, ENNReal.ofReal (Real.exp (-(b*t))) ∂volume.withDensity (exponentialPDF r)) =
      _ * volume.withDensity (exponentialPDF (r+b)) A
  rw [setLIntegral_withDensity_eq_setLIntegral_mul volume (hm r) (by fun_prop) hA,
    withDensity_apply _ hA, ← lintegral_const_mul _ (hm (r+b))]
  refine lintegral_congr fun t ↦ ?_
  rw [Pi.mul_apply]
  rcases lt_or_ge t 0 with ht | ht
  · rw [exponentialPDF_of_neg ht, exponentialPDF_of_neg ht, zero_mul, mul_zero]
  rw [exponentialPDF_of_nonneg ht, exponentialPDF_of_nonneg ht,
    ← ENNReal.ofReal_mul (mul_pos hr (Real.exp_pos _)).le,
    ← ENNReal.ofReal_mul (div_pos hr h).le, mul_assoc, ← Real.exp_add,
    ← mul_assoc, div_mul_cancel₀ _ h.ne', add_mul, neg_add]

private theorem measurableSet_race {κ : Type*} [Fintype κ] (a : κ → ℝ)
    {A : Set ℝ} (hA : MeasurableSet A) {B : Set (κ → ℝ)} (hB : MeasurableSet B) :
    MeasurableSet {q : ℝ × (κ → ℝ) |
      q.1 ∈ A ∧ (∀ i, a i * q.1 < q.2 i) ∧ (fun i ↦ q.2 i - a i * q.1) ∈ B} := by
  have hf : Measurable (fun q : ℝ × (κ → ℝ) ↦ fun i ↦ q.2 i - a i * q.1) := by fun_prop
  have hg : MeasurableSet {q : ℝ × (κ → ℝ) | ∀ i, a i * q.1 < q.2 i} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt (measurable_fst.const_mul (a i))
      ((measurable_pi_apply i).comp measurable_snd)
  exact (measurable_fst hA).inter (hg.inter (hf hB))

private theorem measure_race_prod {κ : Type*} [Fintype κ] {a : κ → ℝ} (ha : ∀ i, 0 < a i)
    {r : ℝ} (hr : 0 < r) {A : Set ℝ} (hA : MeasurableSet A)
    {B : Set (κ → ℝ)} (hB : MeasurableSet B) :
    (expMeasure r).prod (Measure.pi (fun _ : κ ↦ expMeasure 1))
      {q | q.1 ∈ A ∧ (∀ i, a i * q.1 < q.2 i) ∧ (fun i ↦ q.2 i - a i * q.1) ∈ B} =
      ENNReal.ofReal (r / (r + ∑ i, a i)) * expMeasure (r + ∑ i, a i) A *
        Measure.pi (fun _ : κ ↦ expMeasure 1) B := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let μ := Measure.pi (fun _ : κ ↦ expMeasure 1)
  let b := ∑ i, a i
  have hb : 0 ≤ b := Finset.sum_nonneg fun i _ ↦ (ha i).le
  have hpos : ∀ᵐ t ∂expMeasure r, 0 ≤ t := by
    suffices ∀ᵐ t ∂expMeasure r, 0 < t from this.mono fun _ h ↦ h.le
    rw [ae_iff]
    simp only [not_lt]
    change expMeasure r (Iic 0) = 0
    rw [← ofReal_cdf, cdf_expMeasure_eq hr]
    simp
  rw [Measure.prod_apply (measurableSet_race a hA hB), ← integral_survival_expMeasure hr hb hA,
    ← lintegral_indicator hA, ← lintegral_mul_const' (μ B) _ (measure_ne_top _ _)]
  refine lintegral_congr_ae (hpos.mono fun t ht ↦ ?_)
  by_cases htA : t ∈ A
  · simp only [indicator_of_mem htA]
    have he : Prod.mk t ⁻¹' {q : ℝ × (κ → ℝ) |
        q.1 ∈ A ∧ (∀ i, a i * q.1 < q.2 i) ∧ (fun i ↦ q.2 i - a i * q.1) ∈ B} =
        {y | (∀ i, a i * t < y i) ∧ (fun i ↦ y i - a i * t) ∈ B} := by
      ext y
      simp only [mem_preimage, mem_ofPred_eq, htA, true_and]
    rw [he, expMeasure_pi_shift (x := fun i ↦ a i * t)
      (fun i ↦ mul_nonneg (ha i).le ht) hB, ← Finset.sum_mul]
  · simp [htA]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Ω → ℝ} {a : ι → ℝ}

/-- Lemma B.6 in joint law form, with the residuals indexed by the set of
clocks other than j. We condition on the index j ringing first and its
ringing time lying in A. The conditional law of all the other residuals is
the product of the mean-one exponential laws. -/
theorem measure_race_residual (hind : iIndepFun E P) (hl : ∀ i, HasLaw (E i) (expMeasure 1) P)
    (ha : ∀ i, 0 < a i) (j : ι) {A : Set ℝ} (hA : MeasurableSet A)
    {B : Set (↥(Finset.univ.erase j) → ℝ)} (hB : MeasurableSet B) :
    P {ω | E j ω / a j ∈ A ∧ (∀ i : ↥(Finset.univ.erase j), a i * (E j ω / a j) < E i ω) ∧
      (fun i : ↥(Finset.univ.erase j) ↦ E i ω - a i * (E j ω / a j)) ∈ B} =
      ENNReal.ofReal (a j / ∑ i, a i) * expMeasure (∑ i, a i) A *
        Measure.pi (fun _ : ↥(Finset.univ.erase j) ↦ expMeasure 1) B := by
  let S := Finset.univ.erase j
  let T := fun ω ↦ E j ω / a j
  let Y := fun ω (i : S) ↦ E i ω
  have hT : HasLaw T (expMeasure (a j)) P := hasLaw_expMeasure_div (hl j) (ha j)
  have hY : HasLaw Y (Measure.pi (fun _ : S ↦ expMeasure 1)) P :=
    (hind.precomp (g := fun i : S ↦ i.val) Subtype.val_injective).hasLaw_pi (fun i ↦ hl i)
  have hTY : IndepFun T Y P := by
    have hd : Disjoint ({j} : Finset ι) S := by simp [S]
    have hi := hind.indepFun_finset₀ _ _ hd (fun i ↦ (hl i).aemeasurable)
    exact hi.comp ((measurable_pi_apply ⟨j, Finset.mem_singleton_self j⟩).div_const (a j)) measurable_id
  have hsum : a j + ∑ i : S, a i = ∑ i, a i := by
    rw [add_comm, ← Finset.sum_subtype S (fun _ ↦ Iff.rfl) a]
    exact Finset.sum_erase_add _ a (Finset.mem_univ _)
  have hmeas := measurableSet_race (fun i : S ↦ a i) hA hB
  refine ((hTY.hasLaw_prod hT hY).measure_eq hmeas).trans ?_
  rw [measure_race_prod (a := fun i : S ↦ a i) (fun i ↦ ha i) (ha j) hA hB, hsum]

end NonlinearVRJP
