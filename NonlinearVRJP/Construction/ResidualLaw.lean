/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# From joint survival probabilities to the product exponential law

For Proposition 2.1 (`paper/main.tex`, lines 275–298), we pass from the
intersection of finitely many survival events to any Borel event for
the corresponding residuals. The history event D may have probability
zero. We do not divide by its probability.
-/

public section

open MeasureTheory MeasurableSpace Set ProbabilityTheory
open scoped ENNReal

namespace NonlinearVRJP

private theorem ext_pi_Ioi {κ : Type*} [Fintype κ] {μ ν : Measure (κ → ℝ)} [IsFiniteMeasure μ]
    (h : ∀ x : κ → ℝ, μ (univ.pi fun i ↦ Ioi (x i)) =
      ν (univ.pi fun i ↦ Ioi (x i))) : μ = ν := by
  let C := fun _ : κ ↦ range (Ioi : ℝ → Set ℝ)
  have hC (i : κ) : generateFrom (C i) = (inferInstance : MeasurableSpace ℝ) :=
    (borel_eq_generateFrom_Ioi ℝ).symm
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let s : (expMeasure 1).FiniteSpanningSetsIn (range (Ioi : ℝ → Set ℝ)) :=
    ⟨fun n ↦ Ioi (-(n : ℝ)), fun _ ↦ mem_range_self _, fun _ ↦ measure_lt_top _ _, by
      apply eq_univ_of_forall
      intro x
      obtain ⟨n, hn⟩ := exists_nat_gt (-x)
      exact mem_iUnion.mpr ⟨n, neg_lt.mp hn⟩⟩
  let S := Measure.FiniteSpanningSetsIn.pi (C := C) (μ := fun _ ↦ expMeasure 1) (fun _ ↦ s)
  refine Measure.ext_of_generateFrom_of_iUnion _ S.set
    (generateFrom_eq_pi hC (fun _ ↦ s.isCountablySpanning)).symm
    (IsPiSystem.pi (fun _ ↦ isPiSystem_Ioi)) S.spanning S.set_mem (fun _ ↦ measure_ne_top _ _) ?_
  rintro _ ⟨u, hu, rfl⟩
  rw [mem_univ_pi] at hu
  choose x hx using (show ∀ i, ∃ t, Ioi t = u i from hu)
  rw [← funext hx]
  exact h x

private theorem expMeasure_one_Ioi (x : ℝ) :
    expMeasure 1 (Ioi x) = ENNReal.ofReal (Real.exp (-(max x 0))) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  change (expMeasure 1).real (Ioi x) = _
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
    ← cdf_eq_real, cdf_expMeasure_eq zero_lt_one, one_mul]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, max_eq_left hx, sub_sub_cancel]
  · rw [ite_eq_right hx, max_eq_right (le_of_not_ge hx), neg_zero, Real.exp_zero, sub_zero]

/-- If all finite joint survival probabilities factor on D, then every
finite family has the product exponential distribution on D. -/
theorem measure_inter_pi_of_survival {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {R : ι → Ω → ℝ} (hm : ∀ i, AEMeasurable (R i) P)
    (hpos : ∀ᵐ ω ∂P, ∀ i, 0 < R i ω) {D : Set Ω} (hD : NullMeasurableSet D P)
    (hsurv : ∀ (I : Finset ι) (a : ι → ℝ), (∀ i, 0 ≤ a i) →
      P {ω | ω ∈ D ∧ ∀ i ∈ I, a i < R i ω} =
        (∏ i ∈ I, ENNReal.ofReal (Real.exp (-(a i)))) * P D)
    (I : Finset ι) {B : Set (↥I → ℝ)} (hB : MeasurableSet B) :
    P {ω | ω ∈ D ∧ (fun i : I ↦ R i ω) ∈ B} = Measure.pi (fun _ : I ↦ expMeasure 1) B * P D := by
  classical
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let Y := fun ω (i : I) ↦ R i ω
  have hY : AEMeasurable Y (P.restrict D) :=
    AEMeasurable.of_eval fun i ↦ (hm i).restrict
  have he : (P.restrict D).map Y = P D • Measure.pi (fun _ : I ↦ expMeasure 1) := by
    refine ext_pi_Ioi fun x ↦ ?_
    let a := fun i ↦ if h : i ∈ I then max (x ⟨i,h⟩) 0 else (0 : ℝ)
    have ha (i) : 0 ≤ a i := by
      unfold a
      split
      · exact le_max_right _ _
      · exact le_rfl
    have hd (i : I) : a i = max (x i) 0 := by simp [a, i.property]
    rw [Measure.map_apply_of_aemeasurable hY (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi),
      Measure.restrict_apply₀' hD, smul_apply, smul_eq_mul, Measure.pi_pi, mul_comm (P D)]
    refine (measure_congr ?_).trans ((hsurv I a ha).trans ?_)
    · refine Filter.eventuallyEqSet_iff.mpr (hpos.mono fun ω hω ↦ ?_)
      simp only [mem_inter_iff, mem_preimage, mem_univ_pi, mem_ofPred_eq, Y]
      rw [and_comm]
      refine and_congr_right fun _ ↦ ?_
      constructor
      · intro h i hi
        rw [show a i = max (x ⟨i,hi⟩) 0 from hd ⟨i,hi⟩]
        exact max_lt (h ⟨i,hi⟩) (hω i)
      · intro h i
        have hh := h i i.property
        rw [hd] at hh
        exact (le_max_left _ _).trans_lt hh
    · rw [Finset.prod_subtype (F := (inferInstance : Fintype ↥I)) I (fun _ ↦ Iff.rfl)]
      simp only [hd, expMeasure_one_Ioi]
  have he' := congrArg (fun μ : Measure (↥I → ℝ) ↦ μ B) he
  rw [Measure.map_apply_of_aemeasurable hY hB, Measure.restrict_apply₀' hD,
    inter_comm, smul_apply, smul_eq_mul, mul_comm] at he'
  exact he'

end NonlinearVRJP
