/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.TrapLaw

/-!
# Clocks for entry into a star

For the confinement argument of `paper/main.tex`, lines 393–468, we also allow
the first visit to the star to be at a neighbour of the centre. We use the
first clock to enter the centre and reserve the subsequent clocks for returns.
-/

public section

open MeasureTheory ProbabilityTheory

namespace NonlinearVRJP

private lemma indepFun_first_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {χ : ℕ → Ω → ℝ} (hind : iIndepFun χ P) (hm : ∀ k, AEMeasurable (χ k) P) :
    IndepFun (χ 0) (fun ω k ↦ χ (k + 1) ω) P := by
  let i : ({0} : Set ℕ) := ⟨0, rfl⟩
  let j (k : ℕ) : Set.Ioi (0 : ℕ) := ⟨k + 1, Nat.succ_pos _⟩
  have hi := hind.congr fun k ↦ (hm k).ae_eq_mk
  have hh := hi.indepFun_set {0} (Set.Ioi 0) (by simp) fun k ↦ (hm k).measurable_mk
  have ht := hh.comp (measurable_pi_apply i) (Measurable.of_eval fun k ↦ measurable_pi_apply (j k))
  refine ht.congr (hm 0).ae_eq_mk.symm ?_
  filter_upwards [ae_all_iff.mpr fun k ↦ (hm k).ae_eq_mk] with ω hω
  exact funext fun k ↦ (hω (k + 1)).symm

universe u

/-- The lower bound applies also when a neighbour is visited before the centre. -/
theorem exists_entry_probability {w : ℝ → ℝ} {c M : ℝ} (hw : ∀ t, c ≤ t → 0 < w t)
    (hm : MonotoneOn w (Set.Ici c)) (hint : IntegrableOn (fun t ↦ (w t)⁻¹) (Set.Ici c))
    (hM : c ≤ M) :
    ∃ K : ℕ, ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (χ : ℕ → Ω → ℝ),
      iIndepFun χ P → (∀ k, HasLaw (χ k) (expMeasure 1) P) →
      p ≤ P.real ((fun ω k ↦ χ k ω) ⁻¹' trapOut K) ∧
      p ≤ P.real ((fun ω k ↦ χ k ω) ⁻¹'
        {x | x 0 ≤ w c ∧ (fun k ↦ x (k + 1)) ∈ trapBack w c (M + 1) K}) ∧
      p ≤ P.real ((fun ω k ↦ χ k ω) ⁻¹' {x | 2 * w (M + 2) < x 0}) := by
  have hM1 := hM.trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨K, q, hq, hq1, h⟩ := exists_trap_probability.{u} hw hm hint hM1
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let a := (expMeasure 1).real (Set.Iic (w c))
  let b := (expMeasure 1).real (Set.Ioi (2 * w (M + 2)))
  have ha : 0 < a := by
    unfold a
    have hc := hw c le_rfl
    rw [← cdf_eq_real, cdf_expMeasure_eq zero_lt_one, ite_eq_left hc.le]
    simp only [one_mul]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
  have hb : 0 < b := by
    have hW : 0 < w (M + 2) := hw _ (hM.trans (le_add_of_nonneg_right (by norm_num)))
    unfold b
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
      ← cdf_eq_real, cdf_expMeasure_eq zero_lt_one, ite_eq_left (by positivity), sub_sub_cancel]
    exact Real.exp_pos _
  refine ⟨K, min q (min (a * q) b), lt_min hq (lt_min (mul_pos ha hq) hb),
    (min_le_left _ _).trans hq1, ?_⟩
  intro Ω _ P _ χ hind hlaw
  refine ⟨(min_le_left _ _).trans (h P χ hind hlaw).1,
    ((min_le_right _ _).trans (min_le_left _ _)).trans ?_,
    ((min_le_right _ _).trans (min_le_right _ _)).trans ?_⟩
  · let tail := fun ω k ↦ χ (k + 1) ω
    have htail := hind.precomp (g := Nat.succ) Nat.succ_injective
    have hback : q ≤ P.real (tail ⁻¹' trapBack w c (M + 1) K) :=
      (h P _ htail (fun k ↦ hlaw (k + 1))).2.1
    have hfirst : P.real (χ 0 ⁻¹' Set.Iic (w c)) = a :=
      (hlaw 0).measureReal_eq (p := fun x ↦ x ≤ w c) measurableSet_Iic
    have hi := indepFun_first_tail hind (fun k ↦ (hlaw k).aemeasurable)
    have heq := (congrArg ENNReal.toReal
      (hi.measure_inter_preimage_eq_mul (Set.Iic (w c)) _ measurableSet_Iic
        (measurableSet_trapBack w c (M + 1) K))).trans ENNReal.toReal_mul
    change a * q ≤ P.real ((χ 0 ⁻¹' Set.Iic (w c)) ∩ (tail ⁻¹' trapBack w c (M + 1) K))
    exact (mul_le_mul_of_nonneg_left hback ha.le).trans
      (le_of_eq ((congrArg (fun x ↦ x * P.real (tail ⁻¹' trapBack w c (M + 1) K))
        hfirst.symm).trans heq.symm))
  · exact ((hlaw 0).measureReal_eq (p := fun x ↦ 2 * w (M + 2) < x) measurableSet_Ioi).ge

end NonlinearVRJP
