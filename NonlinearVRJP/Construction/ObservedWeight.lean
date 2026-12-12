/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.PositionPath
public import NonlinearVRJP.Construction.ClockLaw
import NonlinearVRJP.Construction.ObservationPartition
import NonlinearVRJP.Construction.Occupation
import NonlinearVRJP.Localisation.NonExplosion
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Local times and jump rates observed up to a fixed time

For Proposition 2.1 (`paper/main.tex`, lines 99–106), we recover each
local time from observations of the position strictly before t. We then
prove measurability and integrability of the rate of a jump from v to j.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph

namespace NonlinearVRJP

/-- We recover an occupation integral from rational observations. A path
constant on a right neighbourhood of each time u visits v at u precisely
when it visits v at all rational times in some open interval (u,q). -/
private lemma exists_measurable_occupation {V Ω : Type*} [DecidableEq V] [MeasurableSpace Ω]
    {X : ℝ → Ω → V} {v : V} {t : ℝ} (ht : 0 ≤ t)
    (hX : ∀ u ∈ Ioo 0 t, MeasurableSet {ω | X u ω = v}) :
    ∃ J : Ω → ℝ, StronglyMeasurable J ∧ ∀ ω,
      (∀ u ∈ Ioo 0 t, ∃ a > u, ∀ r ∈ Ioo u a, X r ω = X u ω) →
      J ω = ∫ u in (0 : ℝ)..t, if X u ω = v then (1 : ℝ) else 0 := by
  let D := ⋃ q : ℚ, ⋃ (_ : (q : ℝ) < t),
    (Iio (q : ℝ) ×ˢ (univ : Set Ω)) ∩
      ⋂ r : ℚ, ⋂ (_ : (r : ℝ) ∈ Ioo 0 (q : ℝ)),
        (Ici (r : ℝ) ×ˢ univ) ∪ (univ ×ˢ {ω | X r ω = v})
  have hD : MeasurableSet D := by
    refine MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun hq ↦ ?_
    refine (measurableSet_Iio.prod MeasurableSet.univ).inter
      (MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun hr ↦ ?_)
    exact (measurableSet_Ici.prod MeasurableSet.univ).union (MeasurableSet.univ.prod
      (hX _ ⟨hr.1, hr.2.trans hq⟩))
  let F := D.indicator (fun _ ↦ (1 : ℝ))
  have hF : StronglyMeasurable F := stronglyMeasurable_const.indicator hD
  refine ⟨fun ω ↦ ∫ u in (0 : ℝ)..t, F (u,ω), ?_, ?_⟩
  · simp_rw [intervalIntegral.integral_of_le ht]
    exact hF.integral_prod_left'
  intro ω hω
  refine intervalIntegral.integral_congr_Ioo_of_le ht ?_
  intro u hu
  obtain ⟨a, ha, hloc⟩ := hω u hu
  have he : (u,ω) ∈ D ↔ X u ω = v := by
    constructor
    · intro h
      obtain ⟨q, -, hq, hq'⟩ := mem_iUnion₂.mp h
      obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (lt_min ha (show u < (q : ℝ) from hq.1))
      have hmem := mem_iInter₂.mp hq' r ⟨hu.1.trans hr, (lt_min_iff.mp hr').2⟩
      have hrv := hmem.resolve_left (fun h' ↦ hr.not_ge h'.1)
      exact (hloc _ ⟨hr, (lt_min_iff.mp hr').1⟩).symm.trans hrv.2
    · intro h
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_min ha hu.2)
      refine mem_iUnion₂.mpr ⟨q, (lt_min_iff.mp hq').2, ⟨hq, mem_univ _⟩,
        mem_iInter₂.mpr fun r hr ↦ ?_⟩
      rcases le_or_gt (r : ℝ) u with hr' | hr'
      · exact Or.inl ⟨hr', mem_univ _⟩
      exact Or.inr ⟨mem_univ _, (hloc _ ⟨hr', hr.2.trans (lt_min_iff.mp hq').1⟩).trans h⟩
  change F (u,ω) = _
  by_cases h : X u ω = v
  · exact (indicator_of_mem (he.mpr h) _).trans (ite_eq_left h).symm
  exact (indicator_of_notMem (mt he.mp h) _).trans (ite_eq_right h).symm

variable {Ω V : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] [Nontrivial V] {G : SimpleGraph V} [G.LocallyFinite]
  {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t)
  (hm : MonotoneOn w (Ici c)) (hc : ∀ v, c ≤ ℓ v)
  (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "Y" => (fun ω e k ↦ χ e k ω)
local notation "L" => (fun ω ↦ localTime g w ℓ ρ (Y ω))
local notation "X" => (fun ω ↦ position g w ℓ ρ (Y ω))

include hw hm hc hind hlaw

/-- Observing the visits to v up to t suffices to recover the local time
at v at time t, almost surely. -/
theorem aestronglyMeasurable_localTime_of_observation [DecidableEq V]
    (hdeg : BddAbove (Set.range fun v ↦ G.degree v)) (hℓ : BddAbove (Set.range ℓ))
    (v : V) {t : ℝ} (ht : 0 ≤ t)
    (hX : ∀ u ∈ Ioo 0 t, MeasurableSet[m] {ω | X ω u = v}) :
    AEStronglyMeasurable[m] (fun ω ↦ L ω v t) P := by
  obtain ⟨J, hJ, he⟩ := @exists_measurable_occupation V Ω _ m (fun u ω ↦ X ω u) v t ht hX
  refine ((stronglyMeasurable_const (b := ℓ v)).add hJ).aestronglyMeasurable.congr ?_
  filter_upwards [ae_clock_regular hconn P χ hind hlaw,
    ae_tendsto_skeleton_time_of_bounded_degree hconn hdeg hw hm hc hℓ ρ P χ hind hlaw] with ω hω htω
  have hloc (u) (hu : u ∈ Ioo 0 t) : ∃ a > u, ∀ r ∈ Ioo u a, X ω r = X ω u := by
    obtain ⟨n, hl, hr⟩ := exists_holding_interval_right rfl htω hu.1.le
    refine ⟨_, hr, fun r h ↦ ?_⟩
    exact (position_between_jumps hw hc hω.1 (hl.trans h.1.le) h.2).trans
      (position_between_jumps hw hc hω.1 hl hr).symm
  change ℓ v + J ω = _
  have h := integral_occupation hw hc hω.1 htω v ht (continuousOn_const (c := (1 : ℝ)))
  rw [he ω hloc, h, intervalIntegral.integral_const, smul_eq_mul, mul_one, add_sub_cancel]

variable [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The jump rate from v to j is integrable and nonnegative and has a
version measurable with respect to the position up to t. -/
theorem observed_weight {I t : ℝ} {d : ℕ} (hℓ : ∀ u, ℓ u ≤ I) (hdeg : ∀ u, G.degree u ≤ d)
    (ht : 0 ≤ t) (v : V) (j : G.neighborSet v) :
    let m := MeasurableSpace.comap (fun ω (s : Icc (0 : ℝ) t) ↦ X ω s.val) inferInstance
    let W := {ω | X ω t = v}.indicator (fun ω ↦ w (L ω j t))
    AEStronglyMeasurable[m] W P ∧ Integrable W P ∧ (0 ≤ᵐ[P] W) := by
  classical
  intro m W
  let : MeasurableSpace Ω := mΩ
  have hd : BddAbove (Set.range fun v ↦ G.degree v) := ⟨d, by rintro _ ⟨u, rfl⟩; exact hdeg u⟩
  have hb : BddAbove (Set.range ℓ) := ⟨I, by rintro _ ⟨u, rfl⟩; exact hℓ u⟩
  have hpos (s : Icc (0:ℝ) t) (u : V) : MeasurableSet[m] {ω | X ω s.val = u} :=
    ⟨_, (show Measurable fun z : Icc (0 : ℝ) t → V ↦ z s from measurable_pi_apply s)
      (measurableSet_singleton u), rfl⟩
  have hL : AEStronglyMeasurable[m] (fun ω ↦ L ω j t) P :=
    aestronglyMeasurable_localTime_of_observation hconn hw hm hc ρ χ hind hlaw hd hb j ht
      (fun u hu ↦ hpos ⟨u, hu.1.le, hu.2.le⟩ j)
  have hn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ h' ↦ h'.1
  have hmin : ∀ᵐ ω ∂P, L ω j t ∈ Icc c (I+t) := by
    filter_upwards [hn] with ω hω
    have hz := localTime_mem_Icc (hG := g) (ρ := ρ) hw hc hω j ht
    exact ⟨(hc j).trans hz.1, hz.2.trans (add_le_add_left (hℓ j) _)⟩
  have hm' : Monotone (fun u ↦ w (max c u)) := fun _ _ h' ↦
    hm (le_max_left _ _) (le_max_left _ _) (max_le_max_left c h')
  have hR {m' : MeasurableSpace Ω} (hL' : AEStronglyMeasurable[m'] (fun ω ↦ L ω j t) P) :
      AEStronglyMeasurable[m'] (fun ω ↦ w (L ω j t)) P := by
    refine (hm'.measurable.comp hL'.stronglyMeasurable_mk.measurable).aestronglyMeasurable.congr ?_
    filter_upwards [hL'.ae_eq_mk, hmin] with ω hω hcω
    exact congrArg w ((congrArg (max c) hω.symm).trans (max_eq_right hcω.1))
  have hX : NullMeasurableSet {ω | X ω t = v} P := by
    obtain ⟨_, _, hD, he, -⟩ := exists_observation_partition hconn hw hm hc ρ χ hind hlaw hd hb ht v
      (A := Set.univ) MeasurableSet.univ
    simpa only [mem_univ, and_true] using (NullMeasurableSet.iUnion hD).congr he.symm
  have hL' := aemeasurable_localTime g ρ hw hm hc (fun e k ↦ (hlaw e k).aemeasurable) hn j
    (aemeasurable_const (b := t))
  have hnn : (0 ≤ᵐ[P] W) := by
    filter_upwards [hmin] with ω hω
    exact indicator_apply_nonneg (fun _ ↦ (hw _ hω.1).le)
  refine ⟨?_, (integrable_const (w (I+t))).mono' ((hR hL'.aestronglyMeasurable).indicator₀ hX) ?_, hnn⟩
  · have hR' := hR hL
    refine (hR'.stronglyMeasurable_mk.indicator (hpos ⟨t, ht, le_rfl⟩ v)).aestronglyMeasurable.congr ?_
    filter_upwards [hR'.ae_eq_mk] with ω he
    by_cases hx : X ω t = v <;> simp [W, hx, he]
  filter_upwards [hmin, hnn] with ω hω hω'
  change ‖W ω‖ ≤ w (I+t)
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ W ω from hω')]
  have hc' : c ≤ I + t := hω.1.trans hω.2
  by_cases hx : ω ∈ {ω | X ω t = v}
  · exact (indicator_of_mem hx _).le.trans (hm hω.1 hc' hω.2)
  exact (indicator_of_notMem hx _).le.trans (hw _ hc').le

end NonlinearVRJP
