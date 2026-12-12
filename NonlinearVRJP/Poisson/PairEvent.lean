/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Measurability of the events for pairs of vertices

For the event Γ in Proposition 4.1 (`paper/main.tex`, lines 612–622)
and the occupation ratios in Propositions 5.5 and 5.7, we recover the
limit inferior from observations at positive rational times. We compare
the eventual lower bounds directly, without any assumption of boundedness.
-/

public section

open Set Filter Topology MeasureTheory

namespace NonlinearVRJP

private theorem liminf_eq_rat_of_continuousOn {f : ℝ → ℝ} (hc : ContinuousOn f (Ioi 0)) :
    liminf f atTop = liminf (fun q : ℚ ↦ f (max (q : ℝ) 1)) atTop := by
  rw [liminf_eq, liminf_eq]
  refine congrArg sSup ?_
  ext a
  simp only [mem_ofPred_eq, eventually_atTop]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨q, hq⟩ := exists_rat_gt t
    exact ⟨q, fun r hr ↦ ht _ (hq.le.trans ((Rat.cast_le.mpr hr).trans (le_max_left _ _)))⟩
  · rintro ⟨q, hq⟩
    refine ⟨max (q : ℝ) 1, ?_⟩
    intro t ht
    obtain ⟨hqt, ht'⟩ := max_le_iff.mp ht
    obtain ⟨u, -, hu, hlim⟩ := Real.exists_seq_rat_strictAnti_tendsto t
    have h := hc.continuousAt (Ioi_mem_nhds (zero_lt_one.trans_le ht'))
    refine ge_of_tendsto (h.tendsto.comp hlim) (.of_forall fun n ↦ ?_)
    have hn := hq (u n) (Rat.cast_le.mp (hqt.trans (hu n).le))
    rw [max_eq_left (ht'.trans (hu n).le)] at hn
    exact hn

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {m : MeasurableSpace Ω}
  {f : Ω → ℝ → ℝ} (hnull : ∀ s : Set Ω, P s = 0 → MeasurableSet[m] s)
  (hf : ∀ t : ℝ, 0 ≤ t → Measurable[m] (fun ω ↦ f ω t))
  (hc : ∀ᵐ ω ∂P, ContinuousOn (f ω) (Ioi 0))

include hnull hf hc

/-- We take the limit inferior in a σ-algebra containing the observations
at fixed nonnegative times and all null sets of the ambient space. -/
theorem measurable_liminf_of_ae_continuousOn :
    Measurable[m] (fun ω ↦ liminf (f ω) atTop) := by
  let F := fun q : ℚ ↦ fun ω ↦ f ω (max (q : ℝ) 1)
  have hF : ∀ q, Measurable[m] (F q) := fun q ↦
    hf _ (zero_le_one.trans (le_max_right _ _))
  have hm : Measurable[m] (fun ω ↦ liminf (fun q ↦ F q ω) atTop) :=
    Measurable.liminf' hF atTop_countable_basis (fun _ ↦ to_countable _)
  intro s hs
  let A := {ω | liminf (fun q ↦ F q ω) atTop ∈ s}
  let B := {ω | liminf (f ω) atTop ∈ s}
  have he : A =ᵐ[P] B := by
    filter_upwards [hc] with ω hω
    exact iff_of_eq (congrArg (fun x ↦ x ∈ s) (liminf_eq_rat_of_continuousOn hω).symm)
  obtain ⟨h₁, h₂⟩ := ae_eq_set.mp he
  have hA : MeasurableSet[m] A := hm hs
  refine ((hA.diff (hnull _ h₁)).union (hnull _ h₂)).congr ?_
  change A \ (A \ B) ∪ (B \ A) = B
  ext ω
  simp only [mem_union, Set.mem_sdiff]
  tauto

/-- The event that the limit inferior of an occupation ratio is positive. -/
theorem measurableSet_pos_liminf : MeasurableSet[m] {ω | 0 < liminf (f ω) atTop} :=
  (measurable_liminf_of_ae_continuousOn (mΩ := mΩ) (P := P) (m := m) (f := f) hnull hf hc)
    measurableSet_Ioi

end NonlinearVRJP
