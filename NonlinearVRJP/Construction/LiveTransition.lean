/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.LiveRate
public import NonlinearVRJP.Construction.LiveWeight
public import NonlinearVRJP.Construction.ConditionalLimit

/-!
# Conditional transition law before explosion

In Proposition 2.1 (`paper/main.tex`, lines 99–106 and 271–311) we use one
extra state from the time of explosion onwards. At any time before explosion
we see precisely the original position history. At each fixed time t the two
right limits hold almost surely through all positive real increments.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

open SimpleGraph
open scoped Live

variable {Ω V : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Nontrivial V] [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [G.LocallyFinite] {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t)
  (hm : Measurable (fun t ↦ w (max c t))) (hc : ∀ v, c ≤ ℓ v)
  (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "S" => (fun ω ↦ skeleton g w ℓ ρ (fun e k ↦ χ e k ω))
local notation "Y" => (fun ω e k ↦ χ e k ω)
local notation "L" => (fun ω ↦ localTime g w ℓ ρ (Y ω))
local notation "X" => (fun ω ↦ livePosition g w ℓ ρ (Y ω))

variable {t : ℝ} {d : ℕ} (hdeg : ∀ u, G.degree u ≤ d) (ht : 0 ≤ t)

include hw hm hc hind hlaw hdeg ht

variable (hℓ : ∀ u, 0 < ℓ u) (hlocal : ∀ a b : ℝ, 0 < a → BddAbove (w '' Icc a b))

include hℓ hlocal

/-- Conditional on the observed path, the rate of exactly one jump from v
to j is the current weight of j when we are at v and zero otherwise. -/
theorem exists_live_conditional_one_jump_rate [P.IsComplete] (v : V) (j : G.neighborSet v) :
    let m := MeasurableSpace.comap (fun ω (s : Icc (0 : ℝ) t) ↦ X ω s.val) inferInstance
    let D := fun h : ℝ ↦ {ω | X ω t = some v ∧ ∃ n : ℕ, (S ω n).time ≤ t ∧
      t < (S ω (n+1)).time ∧ (S ω (n+1)).time ≤ t+h ∧ (S ω (n+1)).pos = j.val ∧
      t+h < (S ω (n+2)).time}
    let W := {ω | X ω t = some v}.indicator (fun ω ↦ w (L ω j t))
    ∃ Q : ℝ → Ω → ℝ, (∀ h, Measurable[m] (Q h)) ∧
      (∀ h, Q h =ᵐ[P] P[(D h).indicator (fun _ ↦ (1 : ℝ)) | m]) ∧
      ∀ᵐ ω ∂P, Tendsto (fun h ↦ Q h ω / h) (𝓝[>] 0) (𝓝 (W ω)) := by
  intro m D W
  let : MeasurableSpace Ω := mΩ
  have hX := measurable_live_position_history hconn hw hm hc ρ χ hind hlaw ht
  obtain ⟨r, hr, hb⟩ := exists_bound_ball_two hconn hℓ hlocal t v
  obtain ⟨hw', hi, hp⟩ := observed_live_weight hconn hw hm hc ρ χ hind hlaw ht hX v j hr hb
  refine exists_measurable_rate_version (M := (d : ℝ) * r)
    (fun h ↦ stronglyMeasurable_condExp.measurable) hw' hp ?_
  intro h hh hh1
  have hD : NullMeasurableSet (D h) P := by
    have hD' := (live_one_jump_bounds hconn hw hm hc ρ χ hind hlaw hdeg ht v hr hb
      (A := univ) MeasurableSet.univ hh hh1 j).1
    rwa [inter_univ] at hD'
  refine condExp_indicator_interval_bounds (measurable_iff_comap_le.mp hX) hD hw' hi hp ?_
  intro A hA
  have hv : MeasurableSet {ω | X ω t = some v} :=
    ((measurable_pi_apply (⟨t, ht, le_rfl⟩ : Icc (0 : ℝ) t)).comp hX)
      (measurableSet_singleton (some v))
  have he : (fun ω ↦ ENNReal.ofReal (W ω)) =
      {ω | X ω t = some v}.indicator (fun ω ↦ ENNReal.ofReal (w (L ω j t))) := by
    funext ω
    by_cases hω : X ω t = some v <;> simp [W, hω]
  rw [he, lintegral_indicator hv, Measure.restrict_restrict hv]
  exact (live_one_jump_bounds hconn hw hm hc ρ χ hind hlaw hdeg ht v hr hb hA hh hh1 j).2

/-- The conditional probability of at least two jumps in (t,t+h] is o(h).
The bound on the rates is local to the current vertex. -/
theorem exists_live_conditional_two_jump_rate [P.IsComplete] :
    let m := MeasurableSpace.comap (fun ω (s : Icc (0 : ℝ) t) ↦ X ω s.val) inferInstance
    let D := fun h : ℝ ↦ {ω | ∃ n : ℕ, (S ω n).time ≤ t ∧ t < (S ω (n+1)).time ∧
      (S ω (n+2)).time ≤ t+h}
    ∃ Q : ℝ → Ω → ℝ, (∀ h, Measurable[m] (Q h)) ∧
      (∀ h, Q h =ᵐ[P] P[(D h).indicator (fun _ ↦ (1 : ℝ)) | m]) ∧
      ∀ᵐ ω ∂P, Tendsto (fun h ↦ Q h ω / h) (𝓝[>] 0) (𝓝 0) := by
  intro m D
  let : MeasurableSpace Ω := mΩ
  have hX := measurable_live_position_history hconn hw hm hc ρ χ hind hlaw ht
  have hsub : m ≤ mΩ := measurable_iff_comap_le.mp hX
  have hx (v : Option V) : MeasurableSet[m] {ω | X ω t = v} :=
    ⟨_, (show Measurable fun z : Icc (0 : ℝ) t → Option V ↦ z ⟨t, ht, le_rfl⟩ from
      measurable_pi_apply _) (measurableSet_singleton v), rfl⟩
  have hn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ q ↦ q.1
  have hs := aemeasurable_skeleton_of_measurable g ρ hw hm hc
    (fun e k ↦ (hlaw e k).aemeasurable) hn
  have hD (h) : NullMeasurableSet (D h) P := by
    unfold D
    simp only [ofPred_exists]
    exact NullMeasurableSet.iUnion fun n ↦
      (nullMeasurableSet_le (hs n).1 aemeasurable_const).inter
        ((nullMeasurableSet_lt aemeasurable_const (hs (n+1)).1).inter
          (nullMeasurableSet_le (hs (n+2)).1 aemeasurable_const))
  refine exists_conditional_zero_rate_of_partition («X» := fun ω ↦ X ω t) hx hD ?_
  rintro (_|v)
  · have he (h) : {ω | X ω t = none} ∩ D h = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ω ⟨hω, n, -, hu, -⟩
      exact (livePosition_eq_none_iff.mp hω) ⟨n+1, hu⟩
    refine ⟨fun _ _ ↦ 0, fun _ ↦ measurable_const, fun h ↦ ?_, ?_⟩
    · simp [he]
    simp
  obtain ⟨r, hr, hbound⟩ := exists_bound_ball_two hconn hℓ hlocal t v
  let M := (d : ℝ) * r
  refine exists_measurable_zero_rate_version (M := M)
    (fun h ↦ stronglyMeasurable_condExp.measurable) ?_
  intro h hh hh1
  have hb := condExp_indicator_interval_bounds hsub
    ((hsub _ (hx (some v))).nullMeasurableSet.inter (hD h))
    (W := fun _ ↦ 1) aestronglyMeasurable_const (integrable_const _)
    (Eventually.of_forall fun _ ↦ zero_le_one) (a := 0) (b := 2 * M^2 * h^2)
  have hpos : 0 ≤ 2 * M^2 * h^2 := by positivity
  have hq := hb (fun A hA ↦ by
    simp only [ENNReal.ofReal_zero, zero_mul, zero_le, true_and, ENNReal.ofReal_one,
      setLIntegral_const, one_mul]
    exact live_two_jump_bound hconn hw hm hc ρ χ hind hlaw hdeg ht v hr hbound hA hh hh1)
  simpa only [max_self, zero_mul, max_eq_left hpos, mul_one] using hq

end NonlinearVRJP
