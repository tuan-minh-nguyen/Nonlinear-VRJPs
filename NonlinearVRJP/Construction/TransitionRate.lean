/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.IntervalRate
import NonlinearVRJP.Construction.SecondInterval
import NonlinearVRJP.Construction.MultipleBound
import NonlinearVRJP.Construction.TwoJumps
import NonlinearVRJP.Construction.LocalTime

/-!
# Transition probabilities conditionally on the observed path

We prove uniform estimates for Proposition 2.1 (`paper/main.tex`, lines
99–106 and 295–310). For each event A observed up to t, we split according
to the last jump number at t. The error in the first-order formula on A
is bounded by a constant times h² times the probability of A.
-/

public section

open SimpleGraph Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace NonlinearVRJP

variable {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Nontrivial V] [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [G.LocallyFinite] {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t)
  (hm : MonotoneOn w (Ici c)) (hc : ∀ v, c ≤ ℓ v)
  (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "S" => (fun ω ↦ skeleton g w ℓ ρ (fun e k ↦ χ e k ω))
local notation "H" => (fun ω ↦ jumpHistory g w ℓ ρ (fun e k ↦ χ e k ω))
local notation "Y" => (fun ω e k ↦ χ e k ω)
local notation "L" => (fun ω ↦ localTime g w ℓ ρ (Y ω))
local notation "X" => (fun ω ↦ position g w ℓ ρ (Y ω))

include hw hc hind hlaw in
/-- After partitioning an observed event by the index of the last jump,
we only need bounds within distance two of the current position. -/
theorem measure_jump_of_partition (hm : Measurable (fun s ↦ w (max c s)))
    {r t h : ℝ} {d : ℕ} (hdeg : ∀ u, G.degree u ≤ d)
    (ht : 0 ≤ t) (hh : 0 ≤ h) (hh1 : h ≤ 1) (v : V) (j : G.neighborSet v)
    (hr : 0 ≤ r) (hbound : ∀ u, G.dist v u ≤ 2 → ∀ s ∈ Icc (ℓ u) (ℓ u + (t + 1)), w s ≤ r)
    {p : Ω → Prop} {A : Set Ω}
    (hpartition : ∃ F : (n : ℕ) → Set (Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ)),
      let D := fun n ↦ {ω | (S ω n).pos = v ∧ H ω n ∈ F n ∧
        (S ω n).time ≤ t ∧ t < (S ω (n+1)).time}
      (∀ n, MeasurableSet (F n)) ∧ (∀ n, NullMeasurableSet (D n) P) ∧
      ({ω | p ω ∧ ω ∈ A} =ᵐ[P] ⋃ n, D n) ∧
      (∀ᵐ ω ∂P, ∀ n, ω ∈ D n ↔ p ω ∧ ω ∈ A ∧
        (S ω n).time ≤ t ∧ t < (S ω (n+1)).time)) :
    let M := (d : ℝ) * r
    let E := {ω | p ω ∧ ω ∈ A}
    let B := {ω | ω ∈ E ∧ ∃ n : ℕ, (S ω n).time ≤ t ∧ t < (S ω (n+1)).time ∧
      (S ω (n+1)).time ≤ t+h ∧ (S ω (n+1)).pos = j.val}
    let C := {ω | ω ∈ E ∧ ∃ n : ℕ, (S ω n).time ≤ t ∧ t < (S ω (n+1)).time ∧
      (S ω (n+1)).time ≤ t+h ∧ (S ω (n+1)).pos = j.val ∧ t+h < (S ω (n+2)).time}
    let W := ∫⁻ ω in E, ENNReal.ofReal (w (L ω j t)) ∂P
    NullMeasurableSet C P ∧ W ≤ ENNReal.ofReal r * P E ∧
      ENNReal.ofReal (h * (1 - 2 * M * h)) * W ≤ P C ∧ P B ≤ ENNReal.ofReal h * W := by
  intro M E B C W
  obtain ⟨F, hF, hd, he, hpart⟩ := hpartition
  let D := fun n ↦ {ω | (S ω n).pos = v ∧ H ω n ∈ F n ∧ (S ω n).time ≤ t ∧
    t < (S ω (n+1)).time}
  let J := fun n ↦ {ω | (S ω n).pos = v ∧ H ω n ∈ F n ∧ (S ω n).time ≤ t ∧
    t < (S ω (n+1)).time ∧ (S ω (n+1)).time ≤ t+h ∧ (S ω (n+1)).pos = j.val}
  let K := fun n ↦ {ω | ω ∈ J n ∧ t+h < (S ω (n+2)).time}
  have hB : B =ᵐ[P] ⋃ n, J n := by
    filter_upwards [hpart] with ω hω
    constructor
    · rintro ⟨⟨hp, ha⟩, n, hl, hu, hnext, hj⟩
      obtain ⟨hv, hf, -⟩ := (hω n).mpr ⟨hp, ha, hl, hu⟩
      exact mem_iUnion.mpr ⟨n, hv, hf, hl, hu, hnext, hj⟩
    · intro hmem
      obtain ⟨n, hv, hf, hl, hu, hnext, hj⟩ := mem_iUnion.mp hmem
      obtain ⟨hp, ha, -⟩ := (hω n).mp ⟨hv, hf, hl, hu⟩
      exact ⟨⟨hp, ha⟩, n, hl, hu, hnext, hj⟩
  have hC : C =ᵐ[P] ⋃ n, K n := by
    filter_upwards [hpart] with ω hω
    constructor
    · rintro ⟨⟨hp, ha⟩, n, hl, hu, hnext, hj, hstop⟩
      obtain ⟨hv, hf, -⟩ := (hω n).mpr ⟨hp, ha, hl, hu⟩
      exact mem_iUnion.mpr ⟨n, ⟨hv, hf, hl, hu, hnext, hj⟩, hstop⟩
    · intro hmem
      obtain ⟨n, ⟨hv, hf, hl, hu, hnext, hj⟩, hstop⟩ := mem_iUnion.mp hmem
      obtain ⟨hp, ha, -⟩ := (hω n).mp ⟨hv, hf, hl, hu⟩
      exact ⟨⟨hp, ha⟩, n, hl, hu, hnext, hj, hstop⟩
  have hn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ q ↦ q.1
  have hx : ∀ e k, AEMeasurable (χ e k) P := fun e k ↦ (hlaw e k).aemeasurable
  have hs := aemeasurable_skeleton_of_measurable g ρ hw hm hc hx hn
  have hK (n) : NullMeasurableSet (K n) P := by
    have hJ : J n = D n ∩ {ω | (S ω (n+1)).time ≤ t+h} ∩
        {ω | (S ω (n+1)).pos = j.val} := by ext ω; simp only [J, D, mem_ofPred_eq,
          mem_inter_iff, and_assoc]
    unfold K
    rw [hJ]
    exact (((hd n).inter (nullMeasurableSet_le (hs (n+1)).1 aemeasurable_const)).inter
      ((hs (n+1)).2.1.nullMeasurableSet_preimage (measurableSet_singleton j.val))).inter
      (nullMeasurableSet_lt aemeasurable_const (hs (n+2)).1)
  refine ⟨(NullMeasurableSet.iUnion hK).congr hC.symm, ?_, ?_⟩
  · rw [← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae hn] with ω hω
    have hu := localTime_mem_Icc (hG := g) (ρ := ρ) hw hc hω j.val ht
    have hj : G.dist v j.val ≤ 2 := (dist_eq_one_iff_adj.mpr j.2).le.trans (by decide)
    exact ENNReal.ofReal_le_ofReal (hbound _ hj _ ⟨hu.1, hu.2.trans
      (add_le_add le_rfl (le_add_of_nonneg_right zero_le_one))⟩)
  have hdD : Pairwise (Function.onFun (AEDisjoint P) D) :=
    aedisjoint_holding hconn hw hc ρ χ hind hlaw (t := t) fun _ _ hω ↦ hω.2.2
  have hdK : Pairwise (Function.onFun (AEDisjoint P) K) :=
    aedisjoint_holding hconn hw hc ρ χ hind hlaw (t := t) fun _ _ hω ↦
      ⟨hω.1.2.2.1, hω.1.2.2.2.1⟩
  have hW : W = ∑' n, ∫⁻ ω in D n, ENNReal.ofReal (w (L ω j t)) ∂P := by
    unfold W E
    rw [Measure.restrict_congr_set he]
    exact lintegral_iUnion₀ hd hdD _
  have hstep (n) := measure_interval_rate_of_measurable hconn hw hm hc ρ χ hind hlaw
    hdeg (t := t) hh n v j hr hbound (hF n)
  rw [hW, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, measure_congr hC,
    measure_iUnion₀ hdK hK, measure_congr hB]
  constructor
  · exact tsum_le_tsum fun n ↦ (hstep n).1.trans
      (measure_second_interval_of_measurable hconn hw hm hc ρ χ hind hlaw
        hdeg ht hh hh1 n v j hr hbound (hF n))
  · exact (measure_iUnion_le J).trans (tsum_le_tsum fun n ↦ (hstep n).2)

variable {I t h : ℝ} {d : ℕ} (hℓ : ∀ u, ℓ u ≤ I) (hdeg : ∀ u, G.degree u ≤ d)
  (ht : 0 ≤ t) (hh : 0 ≤ h) (hh1 : h ≤ 1)
  {A : Set Ω} (hA : MeasurableSet[MeasurableSpace.comap
    (fun (ω : Ω) (s : Icc (0 : ℝ) t) ↦ position (neighborSet_nonempty_of_connected hconn) w ℓ ρ
      (fun e k ↦ χ e k ω) s.val) inferInstance] A)

include hw hm hc hind hlaw hℓ hdeg ht hh hh1 hA

/-- B records the first destination after t and C requires exactly one
jump in (t,t+h]. We retain bounds for both in order to estimate B ∖ C. -/
theorem measure_observed_jump (v : V) (j : G.neighborSet v) :
    let r := w (I + (t + 1))
    let M := (d : ℝ) * r
    let E := {ω | X ω t = v ∧ ω ∈ A}
    let B := {ω | ω ∈ E ∧ ∃ n : ℕ, (S ω n).time ≤ t ∧ t < (S ω (n+1)).time ∧
      (S ω (n+1)).time ≤ t+h ∧ (S ω (n+1)).pos = j.val}
    let C := {ω | ω ∈ E ∧ ∃ n : ℕ, (S ω n).time ≤ t ∧ t < (S ω (n+1)).time ∧
      (S ω (n+1)).time ≤ t+h ∧ (S ω (n+1)).pos = j.val ∧ t+h < (S ω (n+2)).time}
    let W := ∫⁻ ω in E, ENNReal.ofReal (w (L ω j t)) ∂P
    NullMeasurableSet C P ∧ W ≤ ENNReal.ofReal r * P E ∧
      ENNReal.ofReal (h * (1 - 2 * M * h)) * W ≤ P C ∧ P B ≤ ENNReal.ofReal h * W := by
  have hb : BddAbove (Set.range fun v ↦ G.degree v) :=
    ⟨d, by rintro _ ⟨u, rfl⟩; exact hdeg u⟩
  have hb' : BddAbove (Set.range ℓ) := ⟨I, by rintro _ ⟨u, rfl⟩; exact hℓ u⟩
  have hI : c ≤ I + (t + 1) :=
    ((hc v).trans (hℓ v)).trans (le_add_of_nonneg_right (by positivity))
  refine measure_jump_of_partition hconn hw hc ρ χ hind hlaw
    (measurable_weight_max_of_monotoneOn hm) hdeg ht hh hh1 v j (hw _ hI).le ?_
    (exists_observation_partition hconn hw hm hc ρ χ hind hlaw hb hb' ht v hA)
  intro u _ s hs
  exact hm ((hc u).trans hs.1) hI (hs.2.trans (add_le_add (hℓ u) le_rfl))

/-- Uniform quadratic bound for two or more jumps on any observed event. -/
theorem measure_observed_two_jumps :
    let M := (d : ℝ) * w (I + (t + 1))
    P {ω | ω ∈ A ∧ ∃ n : ℕ, (S ω n).time ≤ t ∧ t < (S ω (n+1)).time ∧
      (S ω (n+2)).time ≤ t+h} ≤ ENNReal.ofReal (2 * M^2 * h^2) * P A := by
  have hb : BddAbove (Set.range ℓ) := ⟨I, by rintro _ ⟨u, rfl⟩; exact hℓ u⟩
  have hr := (hw _ (((hc ρ).trans (hℓ ρ)).trans
    (le_add_of_nonneg_right (show 0 ≤ t + 1 by positivity)))).le
  refine measure_two_jumps_sum hconn hw hm hc ρ χ hind hlaw hdeg hb ht hr hA (h := h) ?_
  intro M E B C v j
  obtain ⟨hC, hW, hl, hu⟩ := measure_observed_jump hconn hw hm hc ρ χ hind hlaw
    hℓ hdeg ht hh hh1 hA v j
  refine measure_two_of_rate_bounds hC ?_ hr (mul_nonneg (Nat.cast_nonneg _) hr) hh hW hl hu
  rintro ω ⟨he, n, hl', hu', hnext, hj, -⟩
  exact ⟨he, n, hl', hu', hnext, hj⟩

end NonlinearVRJP
