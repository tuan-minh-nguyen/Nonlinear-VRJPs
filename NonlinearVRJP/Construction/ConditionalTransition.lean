/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.ObservedLimit
public import NonlinearVRJP.Construction.ConditionalLimit
public import NonlinearVRJP.Construction.ObservedWeight

/-!
# Conditional transition rates of the process

For Proposition 2.1 (`paper/main.tex`, lines 99–106 and 271–311), we
condition on the positions up to time t. We prove almost sure limits
of versions of the conditional probabilities, with h tending to zero
through all positive reals. We work under the boundedness and monotonicity
assumptions of Theorem 1.2.
-/

public section

open SimpleGraph Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace NonlinearVRJP

variable {Ω V : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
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

open Topology

variable {I t : ℝ} {d : ℕ} (hℓ : ∀ u, ℓ u ≤ I) (hdeg : ∀ u, G.degree u ≤ d)
  (ht : 0 ≤ t)

include hw hm hc hind hlaw hℓ hdeg ht

/-- On a complete probability space the position history is measurable,
even for clocks defined only up to null sets. -/
theorem measurable_position_history [P.IsComplete] :
    Measurable (fun ω (s : Icc (0 : ℝ) t) ↦ X ω s.val) := by
  apply measurable_iff_comap_le.mpr
  intro A hA
  have hd : BddAbove (Set.range fun v ↦ G.degree v) :=
    ⟨d, by rintro _ ⟨u, rfl⟩; exact hdeg u⟩
  have hb : BddAbove (Set.range ℓ) := ⟨I, by rintro _ ⟨u, rfl⟩; exact hℓ u⟩
  have hv (v : V) : MeasurableSet {ω | X ω t = v ∧ ω ∈ A} := by
    obtain ⟨_, _, hD, he, -⟩ :=
      exists_observation_partition hconn hw hm hc ρ χ hind hlaw hd hb ht v hA
    exact ((NullMeasurableSet.iUnion hD).congr he.symm).measurable_of_complete
  have he : (⋃ v, {ω | X ω t = v ∧ ω ∈ A}) = A := by ext ω; simp
  rw [← he]
  exact MeasurableSet.iUnion hv

/-- Conditional on the position history, the first-order coefficient for
exactly one jump from v to j in (t,t+h] is the weight of j at time t on
the event X(t) = v, and zero elsewhere. -/
theorem exists_conditional_one_jump_rate
    (hX : Measurable (fun ω (s : Icc (0 : ℝ) t) ↦ X ω s.val)) (v : V) (j : G.neighborSet v) :
    let m := MeasurableSpace.comap (fun ω (s : Icc (0 : ℝ) t) ↦ X ω s.val) inferInstance
    let D := fun h : ℝ ↦ {ω | X ω t = v ∧ ∃ n : ℕ, (S ω n).time ≤ t ∧
      t < (S ω (n+1)).time ∧ (S ω (n+1)).time ≤ t+h ∧ (S ω (n+1)).pos = j.val ∧
      t+h < (S ω (n+2)).time}
    let W := {ω | X ω t = v}.indicator (fun ω ↦ w (L ω j t))
    ∃ Q : ℝ → Ω → ℝ, (∀ h, Measurable[m] (Q h)) ∧
      (∀ h, Q h =ᵐ[P] P[(D h).indicator (fun _ ↦ (1 : ℝ)) | m]) ∧
      ∀ᵐ ω ∂P, Tendsto (fun h ↦ Q h ω / h) (𝓝[>] 0) (𝓝 (W ω)) := by
  intro m D W
  let : MeasurableSpace Ω := mΩ
  obtain ⟨hw', hi, hp⟩ := observed_weight hconn hw hm hc ρ χ hind hlaw hℓ hdeg ht v j
  let M := (d : ℝ) * w (I + (t + 1))
  refine exists_measurable_rate_version (M := M)
    (fun h ↦ stronglyMeasurable_condExp.measurable) hw' hp ?_
  intro h hh hh1
  have hD : NullMeasurableSet (D h) P := by
    have hD' := (observed_one_jump_bounds hconn hw hm hc ρ χ hind hlaw hℓ hdeg ht v j
      (A := univ) MeasurableSet.univ hh hh1).1
    rwa [inter_univ] at hD'
  refine condExp_indicator_interval_bounds (measurable_iff_comap_le.mp hX) hD hw' hi hp ?_
  intro A hA
  have hv : MeasurableSet {ω | X ω t = v} :=
    ((measurable_pi_apply (⟨t, ht, le_rfl⟩ : Icc (0 : ℝ) t)).comp hX) (measurableSet_singleton v)
  have he : (fun ω ↦ ENNReal.ofReal (W ω)) =
      {ω | X ω t = v}.indicator (fun ω ↦ ENNReal.ofReal (w (L ω j t))) := by
    funext ω
    by_cases hω : X ω t = v <;> simp [W, hω]
  rw [he, lintegral_indicator hv, Measure.restrict_restrict hv]
  exact (observed_one_jump_bounds hconn hw hm hc ρ χ hind hlaw hℓ hdeg ht v j hA hh hh1).2.2

/-- With the same conditioning, the probability of two or more jumps in
(t,t+h] is o(h) almost surely. -/
theorem exists_conditional_two_jump_rate
    (hX : Measurable (fun ω (s : Icc (0 : ℝ) t) ↦ X ω s.val)) :
    let m := MeasurableSpace.comap (fun ω (s : Icc (0 : ℝ) t) ↦ X ω s.val) inferInstance
    let D := fun h : ℝ ↦ {ω | ∃ n : ℕ, (S ω n).time ≤ t ∧ t < (S ω (n+1)).time ∧
      (S ω (n+2)).time ≤ t+h}
    ∃ Q : ℝ → Ω → ℝ, (∀ h, Measurable[m] (Q h)) ∧
      (∀ h, Q h =ᵐ[P] P[(D h).indicator (fun _ ↦ (1 : ℝ)) | m]) ∧
      ∀ᵐ ω ∂P, Tendsto (fun h ↦ Q h ω / h) (𝓝[>] 0) (𝓝 0) := by
  intro m D
  let : MeasurableSpace Ω := mΩ
  let M := (d : ℝ) * w (I + (t + 1))
  refine exists_measurable_zero_rate_version (M := M)
    (fun h ↦ stronglyMeasurable_condExp.measurable) ?_
  intro h hh hh1
  have hn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ q ↦ q.1
  have hs := aemeasurable_skeleton g ρ hw hm hc (fun e k ↦ (hlaw e k).aemeasurable) hn
  have hD : NullMeasurableSet (D h) P := by
    unfold D
    simp only [ofPred_exists]
    exact NullMeasurableSet.iUnion fun n ↦
      (nullMeasurableSet_le (hs n).1 aemeasurable_const).inter
        ((nullMeasurableSet_lt aemeasurable_const (hs (n+1)).1).inter
          (nullMeasurableSet_le (hs (n+2)).1 aemeasurable_const))
  have hb := condExp_indicator_interval_bounds (measurable_iff_comap_le.mp hX) hD
    (W := fun _ ↦ 1) aestronglyMeasurable_const (integrable_const _)
    (Eventually.of_forall fun _ ↦ zero_le_one) (a := 0) (b := 2 * M^2 * h^2)
  have hpos : 0 ≤ 2 * M^2 * h^2 := by positivity
  suffices hq : ∀ᵐ ω ∂P, max (0 : ℝ) 0 * 1 ≤ (P[(D h).indicator (fun _ ↦ (1 : ℝ)) | m]) ω ∧
      (P[(D h).indicator (fun _ ↦ (1 : ℝ)) | m]) ω ≤ max (2 * M^2 * h^2) 0 * 1 by
    simpa only [max_self, zero_mul, max_eq_left hpos, mul_one] using hq
  apply hb
  intro A hA
  simp only [ENNReal.ofReal_zero, zero_mul, zero_le, true_and, ENNReal.ofReal_one,
    setLIntegral_const, one_mul, inter_comm (D h)]
  exact measure_observed_two_jumps hconn hw hm hc ρ χ hind hlaw hℓ hdeg ht hh hh1 hA

end NonlinearVRJP
