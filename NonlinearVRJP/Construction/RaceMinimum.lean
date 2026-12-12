/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.Race

/-!
# Distribution of the minimum and the minimising index

For Lemma B.6 (`paper/main.tex`, lines 2517–2540), we sum the probabilities
of the disjoint events on which each scaled clock is the strict minimum.
This proves uniqueness almost surely. We then apply the joint law to
any choice of minimiser, including the one made at lines 253–257.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NonlinearVRJP

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι] {E : ι → Ω → ℝ} {a : ι → ℝ} (hind : iIndepFun E P)
  (hl : ∀ i, HasLaw (E i) (expMeasure 1) P) (ha : ∀ i, 0 < a i)

include hind hl ha

/-- The index j minimises the scaled clock strictly with probability
proportional to its rate. -/
theorem measure_strict_min_expMeasure (j : ι) :
    P {ω | ∀ i, i ≠ j → E j ω / a j < E i ω / a i} =
      ENNReal.ofReal (a j / ∑ i, a i) := by
  classical
  have : Nonempty ι := ⟨j⟩
  have hsum : 0 < ∑ i, a i := Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty
  have : IsProbabilityMeasure (expMeasure (∑ i, a i)) := isProbabilityMeasure_expMeasure hsum
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have h := measure_race_residual hind hl ha j MeasurableSet.univ MeasurableSet.univ
  simp only [mem_univ, true_and, and_true, measure_univ, mul_one] at h
  refine Eq.trans (congrArg P ?_) h
  ext ω
  simp only [mem_ofPred_eq, lt_div_iff₀ (ha _), Subtype.forall, Finset.mem_erase,
    Finset.mem_univ, and_true, mul_comm (a _)]

/-- Almost surely there are no ties for the minimum. -/
theorem ae_strict_min_expMeasure [Nonempty ι] :
    ∀ᵐ ω ∂P, ∃ j, ∀ i, i ≠ j → E j ω / a j < E i ω / a i := by
  let f := fun j ↦ {ω | ∀ i, i ≠ j → E j ω / a j < E i ω / a i}
  have hm (j : ι) : NullMeasurableSet (f j) P := by
    simp only [f, ofPred_forall]
    exact NullMeasurableSet.iInter fun i ↦ NullMeasurableSet.iInter fun _ ↦
      nullMeasurableSet_lt ((hl j).aemeasurable.div_const _) ((hl i).aemeasurable.div_const _)
  have hd : Pairwise (Function.onFun Disjoint f) := by
    intro j k hjk
    exact Set.disjoint_left.mpr fun ω hj hk ↦ (hj k hjk.symm).not_ge (hk j hjk).le
  have hsum : 0 < ∑ i, a i := Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty
  have hu : P (⋃ j ∈ Finset.univ, f j) = 1 := by
    rw [measure_biUnion_finset₀ (fun i _ j _ h ↦ hd.aedisjoint h) (fun j _ ↦ hm j)]
    simp_rw [show ∀ j, P (f j) = ENNReal.ofReal (a j / ∑ i, a i) from
      measure_strict_min_expMeasure hind hl ha]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (div_pos (ha i) hsum).le),
      ← Finset.sum_div, div_self hsum.ne', ENNReal.ofReal_one]
  have he : {ω | ∃ j, ∀ i, i ≠ j → E j ω / a j < E i ω / a i} = ⋃ j, f j := by
    ext ω
    simp only [mem_iUnion, f, mem_ofPred_eq]
  rw [ae_iff_measure_eq (by rw [he]; exact NullMeasurableSet.iUnion hm), he, measure_univ]
  simpa only [Finset.mem_univ, iUnion_true] using hu

variable [DecidableEq ι] {J : Ω → ι}
  (hJ : ∀ ω i, E (J ω) ω / a (J ω) ≤ E i ω / a i)

include hJ

/-- Lemma B.6. For every index j and Borel time set A, the joint probability
of the event {J = j, T ∈ A} and a Borel condition B on the remaining
clocks factors into the probability of {J = j, T ∈ A} and the product
exponential measure of B. Here J is any minimiser and T is the minimum. -/
theorem measure_min_residual (j : ι) {A : Set ℝ} (hA : MeasurableSet A)
    {B : Set (↥(Finset.univ.erase j) → ℝ)} (hB : MeasurableSet B) :
    let T := fun ω ↦ E (J ω) ω / a (J ω)
    P {ω | J ω = j ∧ T ω ∈ A ∧
      (fun i : ↥(Finset.univ.erase j) ↦ E i ω - a i * T ω) ∈ B} =
      ENNReal.ofReal (a j / ∑ i, a i) * expMeasure (∑ i, a i) A *
        Measure.pi (fun _ : ↥(Finset.univ.erase j) ↦ expMeasure 1) B := by
  have : Nonempty ι := ⟨j⟩
  refine (measure_congr ?_).trans (measure_race_residual hind hl ha j hA hB)
  filter_upwards [ae_strict_min_expMeasure hind hl ha] with ω hω
  obtain ⟨k, hk⟩ := hω
  have hj : J ω = k := by
    by_contra h
    exact (hk _ h).not_ge (hJ ω k)
  have he : (∀ i : ↥(Finset.univ.erase j), a i * (E j ω / a j) < E i ω) ↔ k = j := by
    constructor
    · intro h
      by_contra hne
      have hlt := h ⟨k, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩
      exact (hk j (Ne.symm hne)).not_ge ((lt_div_iff₀ (ha k)).mpr (by rw [mul_comm]; exact hlt)).le
    · rintro rfl i
      rw [mul_comm]
      exact (lt_div_iff₀ (ha i)).mp (hk i (Finset.mem_erase.mp i.2).1)
  simp only [he, hj]
  by_cases h : k = j <;> simp [h]

/-- Joint distribution of the minimiser and holding time. -/
theorem measure_min_index (j : ι) {A : Set ℝ} (hA : MeasurableSet A) :
    P {ω | J ω = j ∧ E (J ω) ω / a (J ω) ∈ A} =
      ENNReal.ofReal (a j / ∑ i, a i) * expMeasure (∑ i, a i) A := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  simpa only [mem_univ, and_true, measure_univ, mul_one] using
    measure_min_residual hind hl ha hJ j hA MeasurableSet.univ

end NonlinearVRJP
