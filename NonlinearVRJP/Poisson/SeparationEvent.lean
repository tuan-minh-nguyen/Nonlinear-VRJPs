/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.JumpStopping
import NonlinearVRJP.Poisson.WeightLimit
import NonlinearVRJP.Construction.EdgeClocks

/-!
# Separation of vertices of infinite local time

In Proposition 5.7 (`paper/main.tex`, lines 1374–1382), the event includes
a restriction on all vertices of infinite local time. We express this
restriction using observations at integer times in the terminal σ-algebra
of the completed right-continuous filtration.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace NonlinearVRJP

open scoped NNReal MeasureTheory.Filtration

open SimpleGraph

variable {Ω V : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
  [Nontrivial V] [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [G.LocallyFinite]
  {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t)
  (hm : MonotoneOn w (Ici c)) (hc : ∀ v, c ≤ ℓ v)
  (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "Y" => (fun ω e k ↦ χ e k ω)
local notation "X" => (fun ω ↦ position g w ℓ ρ (Y ω))
local notation "L" => (fun ω ↦ localTime g w ℓ ρ (Y ω))
local notation "ℱ" => (positionFiltration P X
  (measurable_position_history_finite hconn hw hm hc ρ χ hind hlaw))₊
local notation "E" => (fun v ↦ Set.ofPred (fun ω ↦ totalLocalTime g w ℓ ρ (Y ω) v = ⊤))

include hw hm hc hind hlaw

/-- We detect divergence at a vertex by checking the local time at
integer times against all integer levels. -/
theorem measurableSet_totalLocalTime_top (v : V) :
    MeasurableSet[⨆ t, ℱ t] (E v) := by
  let D := {ω | ∀ k : ℕ, ∃ n : ℕ, (k : ℝ) < L ω v n}
  have hd : MeasurableSet[⨆ t, ℱ t] D := by
    unfold D
    simp only [Set.ofPred_forall, Set.ofPred_exists]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun n ↦ ?_
    have h := measurable_localTime_right hconn hw hm hc ρ χ hind hlaw v (n : ℝ≥0)
    rw [NNReal.coe_natCast] at h
    exact le_iSup (fun t ↦ ℱ t) (n : ℝ≥0) _ (h measurableSet_Ioi)
  have he : D =ᵐ[P] E v := by
    filter_upwards [ae_clock_regular hconn P χ hind hlaw] with ω hω
    constructor
    · intro h
      by_contra hf
      obtain ⟨C, hC⟩ := (totalLocalTime_ne_top_iff v).mp hf
      obtain ⟨k, hk⟩ := exists_nat_gt C
      obtain ⟨n, hn⟩ := h k
      exact (hk.trans hn).not_ge (localTime_le_of_skeleton_bound hw hc hω.1 v
        (fun m ↦ hC (mem_range_self m)) n)
    · intro h k
      have ht := (tendsto_localTime_atTop_of_eq_top hw hc hω.1 v h).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      exact (ht.eventually (eventually_gt_atTop (k : ℝ))).exists
  rw [← symmDiff_symmDiff_cancel_left D (E v)]
  exact hd.symmDiff (le_iSup (fun t ↦ ℱ t) 0 _
    (Filtration.IsComplete.measurableSet_of_null (measure_symmDiff_eq_zero_iff.mpr he) 0))

/-- The separation event in Proposition 5.7 is measurable at infinity. -/
theorem measurableSet_separated :
    MeasurableSet[⨆ t, ℱ t] {ω |
      let I := {v | totalLocalTime g w ℓ ρ (Y ω) v = ⊤}
      ∀ v ∈ I, ∀ z ∈ I, v ≠ z → 2 ≤ G.dist v z} := by
  let A := ⋃ v : V, ⋃ z : V, ⋃ (_ : v ≠ z), ⋃ (_ : G.dist v z < 2), E v ∩ E z
  have h (v : V) := measurableSet_totalLocalTime_top hconn hw hm hc ρ χ hind hlaw v
  have ha : MeasurableSet[⨆ t, ℱ t] A :=
    MeasurableSet.iUnion fun v ↦ MeasurableSet.iUnion fun z ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun _ ↦ (h v).inter (h z)
  refine ha.compl.congr ?_
  ext ω
  simp only [A, mem_compl_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
  push Not
  exact ⟨fun h v hv z hz hn ↦ le_of_not_gt fun hd ↦ h v z hn hd hv hz,
    fun h v z hn hd hv hz ↦ hd.not_ge (h v hv z hz hn)⟩

end NonlinearVRJP
