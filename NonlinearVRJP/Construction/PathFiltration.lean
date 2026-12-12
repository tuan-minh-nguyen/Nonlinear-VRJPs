/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Completion of the position filtration

For Proposition 5.1(a) (`paper/main.tex`, lines 99–106 and 882–888)
we condition only on observations of the position. We include all null
sets so that a change on an exceptional path preserves adaptedness.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace NonlinearVRJP

open scoped NNReal

variable {Ω V : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace V]
  (P : Measure Ω) [P.IsComplete] (X : Ω → ℝ → V)
  (hX : ∀ t : ℝ≥0, Measurable (fun ω (u : Icc (0 : ℝ) t) ↦ X ω u.val))

/-- The position filtration completed by the null sets of the ambient
probability space. We only observe the path on [0,t]. -/
@[expose] noncomputable def positionFiltration : Filtration ℝ≥0 mΩ where
  seq t :=
    { MeasurableSet' := fun A ↦ ∃ B, MeasurableSet[MeasurableSpace.comap
        (fun ω (u : Icc (0 : ℝ) t) ↦ X ω u.val) inferInstance] B ∧ A =ᵐ[P] B
      measurableSet_empty := ⟨∅, ⟨∅, MeasurableSet.empty, rfl⟩, Eventually.of_forall fun _ ↦ Iff.rfl⟩
      measurableSet_compl := by
        rintro A ⟨B, hB, he⟩
        exact ⟨Bᶜ, hB.compl, he.mono fun _ h ↦ not_congr h⟩
      measurableSet_iUnion := by
        intro A hA
        choose B hB he using hA
        refine ⟨⋃ i, B i, MeasurableSet.iUnion hB, ?_⟩
        filter_upwards [ae_all_iff.mpr he] with ω hω
        simp only [mem_iUnion]; exact exists_congr hω }
  mono' := by
    rintro s t hst A ⟨B, hB, he⟩
    refine ⟨B, ?_, he⟩
    obtain ⟨D, hd, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
    let f := fun (z : Icc (0 : ℝ) t → V) (u : Icc (0 : ℝ) s) ↦
      z ⟨u, u.2.1, u.2.2.trans (show (s : ℝ) ≤ t from hst)⟩
    have hf : Measurable f := Measurable.of_eval fun u ↦ measurable_pi_apply _
    exact ⟨f ⁻¹' D, hf hd, rfl⟩
  le' := by
    rintro t A ⟨B, hB, he⟩
    have hb := measurable_iff_comap_le.mp (hX t) B hB
    exact (hb.nullMeasurableSet.congr he.symm).measurable_of_complete

instance positionFiltration_complete : (positionFiltration P X hX).IsComplete P where
  measurableSet_of_null := by
    intro A ha t
    refine ⟨∅, ⟨∅, MeasurableSet.empty, rfl⟩, ?_⟩
    exact ae_eq_empty.mpr ha

theorem measurableSet_positionFiltration [MeasurableSingletonClass V] {t : ℝ≥0}
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) t) (v : V) :
    MeasurableSet[positionFiltration P X hX t] {ω | X ω u = v} := by
  have hm : Measurable (fun z : Icc (0 : ℝ) t → V ↦ z ⟨u, hu⟩) := measurable_pi_apply _
  exact ⟨_, ⟨_, hm (measurableSet_singleton v), rfl⟩, Eventually.of_forall fun _ ↦ Iff.rfl⟩

theorem exists_position_event {t : ℝ≥0} {A : Set Ω}
    (hA : MeasurableSet[positionFiltration P X hX t] A) :
    ∃ B, MeasurableSet[MeasurableSpace.comap
      (fun ω (u : Icc (0 : ℝ) t) ↦ X ω u.val) inferInstance] B ∧ A =ᵐ[P] B :=
  hA

end NonlinearVRJP
