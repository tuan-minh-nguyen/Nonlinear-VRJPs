/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.TransitionRate
import NonlinearVRJP.Construction.RateLimit

/-!
# Infinitesimal transition probabilities

We prove both estimates of Proposition 2.1 (`paper/main.tex`, lines
99–106) in integral form for every event in the observed past, under
the boundedness and monotonicity assumptions of Theorem 1.2. The clocks
need only be measurable up to null sets.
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

open Topology

variable {I t : ℝ} {d : ℕ} (hℓ : ∀ u, ℓ u ≤ I) (hdeg : ∀ u, G.degree u ≤ d)
  (ht : 0 ≤ t)

include hw hm hc hind hlaw hℓ hdeg ht

/-- Uniform bounds tested on an arbitrary past event. The constants are
independent of both the event and the destination. -/
theorem observed_one_jump_bounds (v : V) (j : G.neighborSet v)
    {A : Set Ω} (hA : MeasurableSet[MeasurableSpace.comap
      (fun ω (s : Icc (0 : ℝ) t) ↦ X ω s.val) inferInstance] A)
    {h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    let D := fun h : ℝ ↦ {ω | X ω t = v ∧ ∃ n : ℕ, (S ω n).time ≤ t ∧
      t < (S ω (n+1)).time ∧ (S ω (n+1)).time ≤ t+h ∧ (S ω (n+1)).pos = j.val ∧
      t+h < (S ω (n+2)).time}
    let M := (d : ℝ) * w (I + (t + 1))
    let E := {ω | X ω t = v ∧ ω ∈ A}
    let W := ∫⁻ ω in E, ENNReal.ofReal (w (L ω j t)) ∂P
    NullMeasurableSet (D h ∩ A) P ∧ W ≠ ∞ ∧
      ENNReal.ofReal (h * (1 - 2 * M * h)) * W ≤ P (D h ∩ A) ∧
      P (D h ∩ A) ≤ ENNReal.ofReal h * W := by
  intro D M E W
  obtain ⟨hC, hW, hl, hu⟩ := measure_observed_jump hconn hw hm hc ρ χ hind hlaw
    hℓ hdeg ht hh hh1 hA v j
  have he : D h ∩ A = {ω | ω ∈ E ∧ ∃ n : ℕ, (S ω n).time ≤ t ∧ t < (S ω (n+1)).time ∧
      (S ω (n+1)).time ≤ t+h ∧ (S ω (n+1)).pos = j.val ∧ t+h < (S ω (n+2)).time} := by
    ext ω
    simp only [D, E, mem_ofPred_eq, mem_inter_iff]
    tauto
  rw [he]
  refine ⟨hC, (hW.trans_lt (lt_top_iff_ne_top.mpr
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)))).ne, hl, ?_⟩
  refine (measure_mono ?_).trans hu
  rintro ω ⟨he', n, hl', hu', hd, hj, -⟩
  exact ⟨he', n, hl', hu', hd, hj⟩

/-- The rate of exactly one jump from v to j after time t, integrated on
any event observed by time t, equals the integral of the current weight
of j on that event and the event that the process is at v. -/
theorem tendsto_observed_one_jump (v : V) (j : G.neighborSet v)
    {A : Set Ω} (hA : MeasurableSet[MeasurableSpace.comap
      (fun ω (s : Icc (0 : ℝ) t) ↦ X ω s.val) inferInstance] A) :
    let D := fun h : ℝ ↦ {ω | X ω t = v ∧ ∃ n : ℕ, (S ω n).time ≤ t ∧
      t < (S ω (n+1)).time ∧ (S ω (n+1)).time ≤ t+h ∧ (S ω (n+1)).pos = j.val ∧
      t+h < (S ω (n+2)).time}
    Tendsto (fun h ↦ P.real (D h ∩ A) / h) (𝓝[>] 0)
      (𝓝 (∫⁻ ω in {ω | X ω t = v ∧ ω ∈ A}, ENNReal.ofReal (w (L ω j t)) ∂P).toReal) := by
  intro D
  have hb (h : ℝ) := observed_one_jump_bounds hconn hw hm hc ρ χ hind hlaw hℓ hdeg ht v j hA (h := h)
  exact tendsto_of_interval_bounds (f := fun h ↦ P (D h ∩ A)) (M := (d : ℝ) * w (I + (t + 1)))
    (hb 0 le_rfl zero_le_one).2.1 (fun _ hh hh1 ↦ (hb _ hh hh1).2.2)

/-- The probability of two or more jumps is o(h) on every past event. -/
theorem tendsto_observed_two_jumps
    {A : Set Ω} (hA : MeasurableSet[MeasurableSpace.comap
      (fun ω (s : Icc (0 : ℝ) t) ↦ X ω s.val) inferInstance] A) :
    let D := fun h : ℝ ↦ {ω | ∃ n : ℕ, (S ω n).time ≤ t ∧ t < (S ω (n+1)).time ∧
      (S ω (n+2)).time ≤ t+h}
    Tendsto (fun h ↦ P.real (A ∩ D h) / h) (𝓝[>] 0) (𝓝 0) := by
  intro D
  exact tendsto_zero_of_quadratic (f := fun h ↦ P (A ∩ D h)) (M := (d : ℝ) * w (I + (t + 1)))
    (measure_ne_top P A) fun _ hh hh1 ↦
      measure_observed_two_jumps hconn hw hm hc ρ χ hind hlaw hℓ hdeg ht hh hh1 hA

end NonlinearVRJP
