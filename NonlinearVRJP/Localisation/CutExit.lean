/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.CutStep

/-!
# First entry and time spent on a cut-set

In Proposition 3.3 of `paper/main.tex`, lines 471–535, we partition the event of
entry into the upper set according to the jump at which the walk first enters it.
We measure occupation from the initial local times.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

variable {V Ω : Type*}

/-- At jump n the path visits W for the first time. -/
def firstEntry (x : ℕ → Ω → V) (W : Set V) (n : ℕ) : Set Ω :=
  {ω | x n ω ∈ W ∧ ∀ k < n, x k ω ∉ W}

theorem no_firstEntry (x : ℕ → Ω → V) (W : Set V) (n : ℕ) (ω : Ω) :
    (∀ m ≤ n, ω ∉ firstEntry x W m) ↔ ∀ m ≤ n, x m ω ∉ W := by
  classical
  constructor
  · intro h m hm he
    have hex : ∃ k, x k ω ∈ W := ⟨m, he⟩
    exact h (Nat.find hex) ((Nat.find_min' hex he).trans hm)
      ⟨Nat.find_spec hex, fun k hk ↦ Nat.find_min hex hk⟩
  · exact fun h m hm he ↦ h m hm he.1

theorem disjoint_firstEntry (x : ℕ → Ω → V) (W : Set V) :
    Pairwise (Function.onFun Disjoint (firstEntry x W)) := by
  intro m n h
  refine Set.disjoint_left.mpr fun ω hm hn ↦ ?_
  rcases h.lt_or_gt with h | h
  · exact hn.2 m h hm.1
  exact hm.2 n h hn.1

variable [MeasurableSpace Ω] {P : Measure Ω}

theorem nullMeasurableSet_firstEntry [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {x : ℕ → Ω → V} (hx : ∀ n, AEMeasurable (x n) P)
    (W : Set V) (n : ℕ) : NullMeasurableSet (firstEntry x W n) P := by
  have hw : MeasurableSet W := W.to_countable.measurableSet
  simp only [firstEntry, Set.ofPred_and, Set.ofPred_forall]
  exact ((hx n).nullMeasurableSet_preimage hw).inter
    (NullMeasurableSet.iInter fun i ↦ NullMeasurableSet.iInter fun _ ↦
      ((hx i).nullMeasurableSet_preimage hw).compl)

theorem integrable_cut_difference [IsProbabilityMeasure P] {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) {X Y : Ω → ℝ} (hx : AEMeasurable X P) (hy : AEMeasurable Y P) :
    Integrable (fun ω ↦ max a (min b (Y ω)) - max a (min b (X ω))) P := by
  have h (Z : Ω → ℝ) (hz : AEMeasurable Z P) :
      Integrable (fun ω ↦ max a (min b (Z ω))) P := by
    have hm : AEMeasurable (fun ω ↦ max a (min b (Z ω))) P :=
      aemeasurable_const.max (aemeasurable_const.min hz)
    refine (integrable_const b).mono' hm.aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (ha.trans (le_max_left _ _))]
      exact max_le hab (min_le_left _ _)
  exact (h _ hy).sub (h _ hx)

end NonlinearVRJP
