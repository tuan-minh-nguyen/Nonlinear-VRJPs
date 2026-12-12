/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.ObservedHistory
public import NonlinearVRJP.Construction.PositionLaw
public import NonlinearVRJP.Construction.NextJump
import NonlinearVRJP.Localisation.NonExplosion

/-!
# Partition by the last jump up to a fixed time

In Proposition 2.1 (`paper/main.tex`, lines 99–106), we test the
transition estimates on an arbitrary event observed up to time t.
On the nth holding interval we express this event in terms of the
jump history at n and survival to t.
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

include hw hm hc hind hlaw

omit [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] hm in
/-- Events contained in distinct holding intervals at t are disjoint
up to a null set. -/
theorem aedisjoint_holding {t : ℝ} {D : ℕ → Set Ω}
    (hd : ∀ n ω, ω ∈ D n → (S ω n).time ≤ t ∧ t < (S ω (n+1)).time) :
    Pairwise (Function.onFun (AEDisjoint P) D) := by
  intro i j hij
  change P (D i ∩ D j) = 0
  apply nonpos_iff_eq_zero.mp
  rw [← measure_empty (μ := P)]
  apply measure_mono_ae
  filter_upwards [ae_clock_regular hconn P χ hind hlaw] with ω hω
  rintro ⟨hi, hj⟩
  have h := monotone_skeleton_time (hG := g) (ρ := ρ) hw hc hω.1
  exfalso
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (hd i ω hi).2.not_ge ((h hlt).trans (hd j ω hj).1)
  · exact (hd j ω hj).2.not_ge ((h hgt).trans (hd i ω hi).1)

/-- After fixing the current vertex, we disintegrate an observation by
the last jump number and record the corresponding events on histories. -/
theorem exists_observation_partition
    (hdeg : BddAbove (Set.range fun v ↦ G.degree v)) (hℓ : BddAbove (Set.range ℓ))
    {t : ℝ} (ht : 0 ≤ t) (v : V) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.comap
      (fun ω (s : Icc (0 : ℝ) t) ↦ X ω s.val) inferInstance] A) :
    ∃ F : (n : ℕ) → Set (Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ)),
      let D := fun n ↦ {ω | (S ω n).pos = v ∧ H ω n ∈ F n ∧
        (S ω n).time ≤ t ∧ t < (S ω (n+1)).time}
      (∀ n, MeasurableSet (F n)) ∧ (∀ n, NullMeasurableSet (D n) P) ∧
      ({ω | X ω t = v ∧ ω ∈ A} =ᵐ[P] ⋃ n, D n) ∧
      (∀ᵐ ω ∂P, ∀ n, ω ∈ D n ↔ X ω t = v ∧ ω ∈ A ∧
        (S ω n).time ≤ t ∧ t < (S ω (n+1)).time) := by
  choose F hF he using fun n ↦ exists_jumpHistory_event hconn hw hc ρ χ hind hlaw n t hA
  let D := fun n ↦ {ω | (S ω n).pos = v ∧ H ω n ∈ F n ∧
    (S ω n).time ≤ t ∧ t < (S ω (n+1)).time}
  have hn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ h ↦ h.1
  have hx : ∀ d k, AEMeasurable (χ d k) P := fun d k ↦ (hlaw d k).aemeasurable
  have hs := aemeasurable_skeleton g ρ hw hm hc hx hn
  have hD : ∀ᵐ ω ∂P, ∀ n, ω ∈ D n ↔ X ω t = v ∧ ω ∈ A ∧
      (S ω n).time ≤ t ∧ t < (S ω (n+1)).time := by
    filter_upwards [hn, ae_all_iff.mpr he] with ω hω h
    intro n
    constructor
    · rintro ⟨hp, hf, hl, hu⟩
      exact ⟨(position_between_jumps hw hc hω hl hu).trans hp, (h n hl hu).mpr hf, hl, hu⟩
    · rintro ⟨hp, ha, hl, hu⟩
      exact ⟨(position_between_jumps hw hc hω hl hu).symm.trans hp, (h n hl hu).mp ha, hl, hu⟩
  refine ⟨F, hF, ?_, ?_, hD⟩
  · intro n
    exact ((hs n).2.1.nullMeasurableSet_preimage (measurableSet_singleton v)).inter
      (((aemeasurable_jumpHistory g ρ hw hm hc hx hn n).nullMeasurableSet_preimage (hF n)).inter
        ((nullMeasurableSet_le (hs n).1 aemeasurable_const).inter
          (nullMeasurableSet_lt aemeasurable_const (hs (n+1)).1)))
  filter_upwards [hD, ae_tendsto_skeleton_time_of_bounded_degree hconn hdeg hw hm hc hℓ
    ρ P χ hind hlaw] with ω hd hω
  change (X ω t = v ∧ ω ∈ A) ↔ ω ∈ ⋃ n, D n
  obtain ⟨n, hl, hu⟩ := exists_holding_interval_right rfl hω ht
  constructor
  · rintro ⟨hp, ha⟩
    exact mem_iUnion.mpr ⟨n, (hd n).mpr ⟨hp, ha, hl, hu⟩⟩
  · intro h
    obtain ⟨m, hm'⟩ := mem_iUnion.mp h
    exact ⟨((hd m).mp hm').1, ((hd m).mp hm').2.1⟩

end NonlinearVRJP
