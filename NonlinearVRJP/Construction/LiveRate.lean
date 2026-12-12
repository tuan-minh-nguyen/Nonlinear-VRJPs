/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.LiveObservation
public import NonlinearVRJP.Construction.TransitionRate
import NonlinearVRJP.Construction.MultipleBound
import NonlinearVRJP.Construction.FiniteBall
import Mathlib.Tactic.Ring

/-!
# Local bounds on transition probabilities

For Proposition 2.1 (`paper/main.tex`, lines 295–311) we first fix the position
at time t. Only the rates within distance two matter, even if the process
can explode.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP


/-- By local boundedness we can bound all the rates needed for the next
two jumps at v. We take the maximum over a finite ball. -/
theorem exists_bound_ball_two {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {w : ℝ → ℝ} {ℓ : V → ℝ}
    (hℓ : ∀ u, 0 < ℓ u) (hlocal : ∀ a b : ℝ, 0 < a → BddAbove (w '' Icc a b))
    (t : ℝ) (v : V) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ u, G.dist v u ≤ 2 → ∀ s ∈ Icc (ℓ u) (ℓ u + (t + 1)), w s ≤ r := by
  choose b hb using fun u ↦ hlocal (ℓ u) (ℓ u + (t+1)) (hℓ u)
  obtain ⟨r, hr⟩ := ((finite_setOf_dist_le hconn v 2).image b).bddAbove
  exact ⟨max r 0, le_max_right _ _, fun u hu s hs ↦
    (hb u (mem_image_of_mem w hs)).trans
      ((hr (mem_image_of_mem b hu)).trans (le_max_left _ _))⟩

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

variable (v : V) {r : ℝ} (hr : 0 ≤ r)
  (hbound : ∀ u, G.dist v u ≤ 2 → ∀ s ∈ Icc (ℓ u) (ℓ u + (t + 1)), w s ≤ r)
  {A : Set Ω} (hA : MeasurableSet[MeasurableSpace.comap
    (fun (ω : Ω) (s : Icc (0 : ℝ) t) ↦ livePosition (neighborSet_nonempty_of_connected hconn)
      w ℓ ρ (fun e k ↦ χ e k ω) s.val) inferInstance] A)
  {h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1)

include hr hbound hA hh hh1

/-- Bounds for exactly one jump to the specified neighbour, on each event
in the history of the process up to t. -/
theorem live_one_jump_bounds (j : G.neighborSet v) :
    let D := {ω | X ω t = some v ∧ ∃ n : ℕ, (S ω n).time ≤ t ∧
      t < (S ω (n+1)).time ∧ (S ω (n+1)).time ≤ t+h ∧ (S ω (n+1)).pos = j.val ∧
      t+h < (S ω (n+2)).time}
    let M := (d : ℝ) * r
    let E := {ω | X ω t = some v ∧ ω ∈ A}
    let W := ∫⁻ ω in E, ENNReal.ofReal (w (L ω j t)) ∂P
    NullMeasurableSet (D ∩ A) P ∧
      ENNReal.ofReal (h * (1 - 2 * M * h)) * W ≤ P (D ∩ A) ∧
      P (D ∩ A) ≤ ENNReal.ofReal h * W := by
  intro D M E W
  obtain ⟨hC, -, hl, hu⟩ := measure_jump_of_partition hconn hw hc ρ χ hind hlaw hm
    hdeg ht hh hh1 v j hr hbound
    (exists_live_observation_partition hconn hw hm hc ρ χ hind hlaw ht v hA)
  have he : D ∩ A = {ω | ω ∈ E ∧ ∃ n : ℕ, (S ω n).time ≤ t ∧ t < (S ω (n+1)).time ∧
      (S ω (n+1)).time ≤ t+h ∧ (S ω (n+1)).pos = j.val ∧ t+h < (S ω (n+2)).time} := by
    ext ω
    simp only [D, E, mem_ofPred_eq, mem_inter_iff, and_assoc, and_left_comm, and_comm]
  rw [he]
  refine ⟨hC, hl, (measure_mono ?_).trans hu⟩
  rintro ω ⟨he', n, hl', hu', hd, hj, -⟩
  exact ⟨he', n, hl', hu', hd, hj⟩

/-- For a fixed initial position v at t we sum the quadratic estimates
over the finitely many first destinations. -/
theorem live_two_jump_bound :
    let M := (d : ℝ) * r
    let D := {ω | ∃ n : ℕ, (S ω n).time ≤ t ∧ t < (S ω (n+1)).time ∧
      (S ω (n+2)).time ≤ t+h}
    P (({ω | X ω t = some v} ∩ D) ∩ A) ≤ ENNReal.ofReal (2 * M^2 * h^2) * P A := by
  intro M D
  let E := {ω | X ω t = some v ∧ ω ∈ A}
  let B := fun j : G.neighborSet v ↦ {ω | ω ∈ E ∧ ∃ n : ℕ,
    (S ω n).time ≤ t ∧ t < (S ω (n+1)).time ∧ (S ω (n+1)).time ≤ t+h ∧
    (S ω (n+1)).pos = j.val}
  let C := fun j : G.neighborSet v ↦ {ω | ω ∈ E ∧ ∃ n : ℕ,
    (S ω n).time ≤ t ∧ t < (S ω (n+1)).time ∧ (S ω (n+1)).time ≤ t+h ∧
    (S ω (n+1)).pos = j.val ∧ t+h < (S ω (n+2)).time}
  have hM : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) hr
  have hdiff (j : G.neighborSet v) :
      P (B j \ C j) ≤ ENNReal.ofReal (2 * M * r * h^2) * P A := by
    obtain ⟨hC, hW, hl, hu⟩ := measure_jump_of_partition hconn hw hc ρ χ hind hlaw hm
      hdeg ht hh hh1 v j hr hbound
      (exists_live_observation_partition hconn hw hm hc ρ χ hind hlaw ht v hA)
    refine (measure_two_of_rate_bounds hC ?_ hr hM hh hW hl hu).trans
      (mul_le_mul_of_nonneg_left (measure_mono fun _ h ↦ h.2) bot_le)
    rintro ω ⟨he, n, hl', hu', hnext, hj, -⟩
    exact ⟨he, n, hl', hu', hnext, hj⟩
  refine (measure_mono_ae (t := ⋃ j, B j \ C j) ?_).trans
    ((measure_iUnion_fintype_le P _).trans ((Finset.sum_le_sum (fun j _ ↦ hdiff j)).trans ?_))
  · filter_upwards [ae_clock_regular hconn P χ hind hlaw] with ω hω
    rintro ⟨⟨hv, n, hl, hu, h2⟩, ha⟩
    have hmono := monotone_skeleton_time (hG := g) (ρ := ρ) hw hc hω.1
    have hx : (S ω n).pos = v := (position_between_jumps hw hc hω.1 hl hu).symm.trans
      (livePosition_eq_some_iff.mp hv).2
    have hadj := adj_skeleton_pos_succ g w ℓ ρ (Y ω) n
    rw [hx] at hadj
    let j : G.neighborSet v := ⟨(S ω (n+1)).pos, hadj⟩
    refine mem_iUnion.mpr ⟨j, ⟨⟨hv, ha⟩, n, hl, hu,
      (hmono (Nat.le_succ (n+1))).trans h2, rfl⟩, ?_⟩
    rintro ⟨-, m, hm₁, hm₂, -, -, hlast⟩
    have hmn : m = n := le_antisymm
      (le_of_not_gt fun h ↦ hu.not_ge ((hmono h).trans hm₁))
      (le_of_not_gt fun h ↦ hm₂.not_ge ((hmono h).trans hl))
    subst m
    exact hlast.not_ge h2
  rw [Finset.sum_const, Finset.card_univ, G.card_neighborSet_eq_degree, nsmul_eq_mul,
    ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
  calc
    _ ≤ (d : ℝ) * (2 * M * r * h^2) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdeg v)) (by positivity)
    _ = _ := by unfold M; ring

end NonlinearVRJP
