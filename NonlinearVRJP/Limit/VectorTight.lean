/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Limit.Tight
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.MeasureTheory.Measure.Real

/-!
# Tightness of the joint laws at all vertices

For Theorem 1.3 (`paper/main.tex`, lines 2289–2292), we combine the
tail estimate and the modulus of continuity at each vertex. We work
with the maximum norm and choose a common time increment for all vertices.
-/

public section

open Set MeasureTheory

namespace NonlinearVRJP

variable {I V Ω : Type*} [MetricSpace I] [Fintype V] [Nontrivial V] [MeasurableSpace Ω]

private lemma exists_lt_abs_of_lt_norm {f : V → ℝ} {a : ℝ} (h : a < ‖f‖) :
    ∃ i, a < |f i| := by
  by_contra! he
  exact h.not_ge ((pi_norm_le_iff_of_nonempty f).mpr fun i ↦
    by simpa only [Real.norm_eq_abs] using he i)

private lemma measureReal_le_of_vertex_bounds {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Set Ω} (B : V → Set Ω) {η : ℝ} (h : A ⊆ ⋃ i, B i)
    (hb : ∀ i, P.real (B i) ≤ η / Fintype.card V) : P.real A ≤ η := by
  have hc : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine (measureReal_mono h).trans ((measureReal_iUnion_fintype_le B).trans
    ((Finset.sum_le_sum fun i _ ↦ hb i).trans ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne']

/-- We pass from estimates on the original probability space to tightness
of the laws of the vector of continuous paths. -/
theorem isTightMeasureSet_vector_paths (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℕ → Ω → C(I, V → ℝ)) (hu : ∀ n, Measurable (U n))
    {r : ℕ → ℝ} (hr : ∀ n, 1 ≤ r n) {C : ℝ} (hC : 0 < C)
    (htail : ∀ n i, ∀ L : ℝ, 0 < L →
      P.real {ω | ∃ t, C / r n + L < |U n ω t i|} ≤ C / L ^ 2)
    (hmod : ∀ i, ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∃ d > (0 : ℝ), ∀ n,
      P.real {ω | ∃ s t, dist s t ≤ d ∧ ε < |U n ω t i - U n ω s i|} ≤ η) :
    IsTightMeasureSet (Set.range fun n ↦ P.map (U n)) := by
  let : ∀ n, IsProbabilityMeasure (P.map (U n)) := fun n ↦
    (Measure.isProbabilityMeasure_map_iff (hu n).aemeasurable).mpr inferInstance
  have hc : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply isTightMeasureSet_continuousMap_of_modulus
  · intro η hη
    let p := η / Fintype.card V
    have hp : 0 < p := div_pos hη hc
    let L := max 1 (C / p)
    have hL : 1 ≤ L := le_max_left _ _
    have hL' : 0 < L := zero_lt_one.trans_le hL
    have hbound : C / L ^ 2 ≤ p := by
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact (div_le_iff₀ hp).mp (le_trans (le_max_right _ _) (le_self_pow₀ hL (by decide)))
    refine ⟨C + L, fun n ↦ ?_⟩
    have ho : IsOpen {f : C(I, V → ℝ) | ∃ t, C + L < ‖f t‖} := by
      rw [ofPred_exists]
      exact isOpen_iUnion fun t ↦ isOpen_lt continuous_const (continuous_eval_const t).norm
    rw [map_measureReal_apply (hu n) ho.measurableSet]
    refine measureReal_le_of_vertex_bounds
      (fun i ↦ {ω | ∃ t, C / r n + L < |U n ω t i|}) ?_
      (fun i ↦ (htail n i L hL').trans hbound)
    rintro ω ⟨t, ht⟩
    obtain ⟨i, hi⟩ := exists_lt_abs_of_lt_norm ht
    exact mem_iUnion.mpr ⟨i, t, lt_of_le_of_lt
      (add_le_add (div_le_self hC.le (hr n)) le_rfl) hi⟩
  · intro ε hε η hη
    choose d hd hb using fun i ↦ hmod i ε hε _ (div_pos hη hc)
    obtain ⟨j, hj⟩ := Finite.exists_min d
    refine ⟨d j, hd j, fun n ↦ ?_⟩
    have ho : IsOpen {f : C(I, V → ℝ) | ∃ s t, dist s t ≤ d j ∧ ε < ‖f t - f s‖} := by
      apply isOpen_iff_forall_mem_open.mpr
      rintro f ⟨s, t, hst, ht⟩
      exact ⟨{g | ε < ‖g t - g s‖}, fun _ h ↦ ⟨s, t, hst, h⟩,
        isOpen_lt continuous_const ((continuous_eval_const t).sub (continuous_eval_const s)).norm,
        ht⟩
    rw [map_measureReal_apply (hu n) ho.measurableSet]
    refine measureReal_le_of_vertex_bounds
      (fun i ↦ {ω | ∃ s t, dist s t ≤ d i ∧ ε < |U n ω t i - U n ω s i|}) ?_
      (fun i ↦ hb i n)
    rintro ω ⟨s, t, hst, ht⟩
    obtain ⟨i, hi⟩ := exists_lt_abs_of_lt_norm ht
    exact mem_iUnion.mpr ⟨i, s, t, hst.trans (hj i), hi⟩

end NonlinearVRJP
