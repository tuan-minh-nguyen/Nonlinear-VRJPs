/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.ObservedHistory
public import NonlinearVRJP.Construction.HistoryMeasurable

/-!
# Observation of the process up to explosion

For Proposition 2.1 (`paper/main.tex`, lines 99–106 and 271–311), we allow an
explosion time. We record the position as `some v` while the process is at `v`
and as `none` from explosion onwards. For an observation at time `t` while
the process is alive we can recover every earlier position from the jump
history through the last jump at or before `t`.
-/

@[expose] public section

open SimpleGraph Set MeasureTheory ProbabilityTheory Filter

namespace NonlinearVRJP

namespace Live

/-- We equip the countable vertex set with an extra state for explosion
and take all subsets of the enlarged space to be measurable. -/
scoped instance measurableSpaceOption {V : Type*} : MeasurableSpace (Option V) := ⊤

scoped instance measurableSingletonOption {V : Type*} :
    MeasurableSingletonClass (Option V) := ⟨fun _ ↦ trivial⟩

end Live

open scoped Live

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- At a time strictly before explosion, there is a jump strictly after that time. -/
def alive (g : ∀ v, (G.neighborSet v).Nonempty) (w : ℝ → ℝ) (ℓ : V → ℝ)
    (ρ : V) (χ : G.Dart → ℕ → ℝ) (t : ℝ) : Prop :=
  ∃ n, t < (skeleton g w ℓ ρ χ n).time

open Classical in
/-- The process with the extra state `none` at and after the explosion time. -/
noncomputable def livePosition (g : ∀ v, (G.neighborSet v).Nonempty) (w : ℝ → ℝ)
    (ℓ : V → ℝ) (ρ : V) (χ : G.Dart → ℕ → ℝ) (t : ℝ) : Option V :=
  if alive g w ℓ ρ χ t then some (position g w ℓ ρ χ t) else none

variable {w : ℝ → ℝ} {ℓ : V → ℝ} {c : ℝ}

section Path

variable {g : ∀ v, (G.neighborSet v).Nonempty} {ρ : V} {χ : G.Dart → ℕ → ℝ} {t : ℝ}

/-- Before any later jump we recover the original position. -/
theorem livePosition_eq_some_of_lt {n : ℕ} (h : t < (skeleton g w ℓ ρ χ n).time) :
    livePosition g w ℓ ρ χ t = some (position g w ℓ ρ χ t) := by
  exact ite_eq_left (show alive g w ℓ ρ χ t from ⟨n, h⟩)

theorem livePosition_eq_some_iff {v : V} :
    livePosition g w ℓ ρ χ t = some v ↔
      alive g w ℓ ρ χ t ∧ position g w ℓ ρ χ t = v := by
  by_cases h : alive g w ℓ ρ χ t <;> simp [livePosition, h]

theorem livePosition_eq_none_iff :
    livePosition g w ℓ ρ χ t = none ↔ ¬alive g w ℓ ρ χ t := by
  by_cases h : alive g w ℓ ρ χ t <;> simp [livePosition, h]

/-- We locate the holding interval by taking the first jump strictly after `t`. -/
theorem exists_holding_interval_of_alive (ht : 0 ≤ t) (h : alive g w ℓ ρ χ t) :
    ∃ n, (skeleton g w ℓ ρ χ n).time ≤ t ∧ t < (skeleton g w ℓ ρ χ (n+1)).time := by
  unfold alive at h
  have hp := (Nat.find_pos h).mpr (show ¬t < (skeleton g w ℓ ρ χ 0).time from not_lt.mpr ht)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  exact ⟨n, le_of_not_gt (Nat.find_min h (by rw [hn]; exact n.lt_succ_self)),
    by simpa only [hn] using Nat.find_spec h⟩

end Path

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Nontrivial V] [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t)
  (hm : Measurable (fun u ↦ w (max c u))) (hc : ∀ v, c ≤ ℓ v)
  (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "Y" => (fun ω e k ↦ χ e k ω)
local notation "S" => (fun ω ↦ skeleton g w ℓ ρ (Y ω))
local notation "H" => (fun ω ↦ jumpHistory g w ℓ ρ (Y ω))
local notation "X" => (fun ω ↦ livePosition g w ℓ ρ (Y ω))

include hw hc hind hlaw

/-- On the event of a later jump we can test an observation up to time `t`
on the history through jump `n`. -/
theorem exists_live_jumpHistory_event_before (n : ℕ) (t : ℝ) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.comap
      (fun ω (s : Icc (0 : ℝ) t) ↦ X ω s.val) inferInstance] A) :
    ∃ C : Set (Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ)), MeasurableSet C ∧
      ∀ᵐ ω ∂P, t < (S ω (n+1)).time → (ω ∈ A ↔ H ω n ∈ C) := by
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  let f := fun z (s : Icc (0 : ℝ) t) ↦ some (readPosition (G := G) s.val n z)
  have hf : Measurable f := Measurable.of_eval fun s ↦
    (measurable_of_countable some).comp (measurable_readPosition s.val n)
  refine ⟨f ⁻¹' B, hf hB, ?_⟩
  filter_upwards [ae_clock_regular hconn P χ hind hlaw] with ω hω
  intro hu
  have he : f (H ω n) = fun s : Icc (0 : ℝ) t ↦ X ω s.val := by
    funext s
    have hsu := s.property.2.trans_lt hu
    exact (congrArg some (readPosition_jumpHistory hw hc hω.1 n s.property.1 hsu)).trans
      (livePosition_eq_some_of_lt hsu).symm
  simp only [mem_preimage, he]

include hm

/-- For a vertex `v`, we partition the event that the position is `some v`
at time `t` according to the last jump index. We impose no condition on
explosion after `t`. -/
theorem exists_live_observation_partition {t : ℝ} (ht : 0 ≤ t) (v : V) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.comap
      (fun ω (s : Icc (0 : ℝ) t) ↦ X ω s.val) inferInstance] A) :
    ∃ F : (n : ℕ) → Set (Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ)),
      let D := fun n ↦ {ω | (S ω n).pos = v ∧ H ω n ∈ F n ∧
        (S ω n).time ≤ t ∧ t < (S ω (n+1)).time}
      (∀ n, MeasurableSet (F n)) ∧ (∀ n, NullMeasurableSet (D n) P) ∧
      ({ω | X ω t = some v ∧ ω ∈ A} =ᵐ[P] ⋃ n, D n) ∧
      (∀ᵐ ω ∂P, ∀ n, ω ∈ D n ↔ X ω t = some v ∧ ω ∈ A ∧
        (S ω n).time ≤ t ∧ t < (S ω (n+1)).time) := by
  choose F hF he using fun n ↦ exists_live_jumpHistory_event_before hconn hw hc ρ χ hind hlaw n t hA
  let D := fun n ↦ {ω | (S ω n).pos = v ∧ H ω n ∈ F n ∧
    (S ω n).time ≤ t ∧ t < (S ω (n+1)).time}
  have hn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ h ↦ h.1
  have hx : ∀ d k, AEMeasurable (χ d k) P := fun d k ↦ (hlaw d k).aemeasurable
  have hs := aemeasurable_skeleton_of_measurable g ρ hw hm hc hx hn
  have hD : ∀ᵐ ω ∂P, ∀ n, ω ∈ D n ↔ X ω t = some v ∧ ω ∈ A ∧
      (S ω n).time ≤ t ∧ t < (S ω (n+1)).time := by
    filter_upwards [hn, ae_all_iff.mpr he] with ω hω h
    intro n
    constructor
    · rintro ⟨hp, hf, hl, hu⟩
      exact ⟨livePosition_eq_some_iff.mpr ⟨⟨n+1, hu⟩,
        (position_between_jumps hw hc hω hl hu).trans hp⟩, (h n hu).mpr hf, hl, hu⟩
    · rintro ⟨hp, ha, hl, hu⟩
      exact ⟨(position_between_jumps hw hc hω hl hu).symm.trans
        (livePosition_eq_some_iff.mp hp).2, (h n hu).mp ha, hl, hu⟩
  refine ⟨F, hF, ?_, ?_, hD⟩
  · intro n
    exact ((hs n).2.1.nullMeasurableSet_preimage (measurableSet_singleton v)).inter
      (((aemeasurable_jumpHistory_of_measurable g ρ hw hm hc hx hn n).nullMeasurableSet_preimage
        (hF n)).inter ((nullMeasurableSet_le (hs n).1 aemeasurable_const).inter
          (nullMeasurableSet_lt aemeasurable_const (hs (n+1)).1)))
  filter_upwards [hD] with ω hd
  change (X ω t = some v ∧ ω ∈ A) ↔ ω ∈ ⋃ n, D n
  constructor
  · rintro ⟨hp, ha⟩
    obtain ⟨n, hl, hu⟩ := exists_holding_interval_of_alive ht (livePosition_eq_some_iff.mp hp).1
    exact mem_iUnion.mpr ⟨n, (hd n).mpr ⟨hp, ha, hl, hu⟩⟩
  · intro h
    obtain ⟨n, hn'⟩ := mem_iUnion.mp h
    exact ⟨((hd n).mp hn').1, ((hd n).mp hn').2.1⟩

/-- On a complete probability space we have measurability of the whole
position history, including the extra state in case of explosion. -/
theorem measurable_live_position_history [P.IsComplete] {t : ℝ} (_ht : 0 ≤ t) :
    Measurable (fun ω (s : Icc (0 : ℝ) t) ↦ X ω s.val) := by
  apply Measurable.of_eval
  intro s
  have hv (v : V) : MeasurableSet {ω | X ω s.val = some v} := by
    obtain ⟨_, _, hD, he, -⟩ := exists_live_observation_partition hconn hw hm hc ρ χ hind
      hlaw (t := s.val) s.property.1 v MeasurableSet.univ
    simpa only [mem_univ, and_true] using
      ((NullMeasurableSet.iUnion hD).congr he.symm).measurable_of_complete
  apply measurable_to_countable'
  rintro (_ | v)
  · change MeasurableSet {ω | X ω s.val = none}
    have he : {ω | X ω s.val = none} = (⋃ v, {ω | X ω s.val = some v})ᶜ := by
      ext ω
      cases h : X ω s.val <;> simp [h]
    rw [he]
    exact (MeasurableSet.iUnion hv).compl
  · exact hv v

end NonlinearVRJP
