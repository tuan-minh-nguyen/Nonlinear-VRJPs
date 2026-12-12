/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.RecordPath
public import NonlinearVRJP.Construction.JumpCompensation
import Mathlib.Tactic.Linarith

/-!
# Rate bound at a first visit to a new boundary

In Proposition 2.2, `paper/main.tex`, lines 316–372, we charge the reciprocal
of the maximum initial rate on the new boundary to the first jump reaching it.
For a fixed possible destination, the expected charge is bounded by the expected
length of the holding interval before the time horizon.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

private theorem lintegral_clipped_time {s t T : ℝ} {f : ℝ → ℝ≥0∞}
    (hf : ∀ u, f u ≤ 1) (hz : ∀ u, T < u → f u = 0) :
    (∫⁻ u : ℝ, if s ≤ u ∧ u < t then f u else 0) ≤
      ENNReal.ofReal (min t T - min s T) := by
  rw [← Real.volume_Icc, ← lintegral_indicator_one measurableSet_Icc]
  refine lintegral_mono fun u ↦ ?_
  split
  next hu =>
    by_cases h : T < u
    · rw [hz _ h]
      exact bot_le
    rw [indicator_of_mem (show u ∈ Icc (min s T) (min t T) from
        ⟨(min_le_left _ _).trans hu.1, le_min hu.2.le (le_of_not_gt h)⟩)]
    exact hf u
  exact bot_le

variable {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Nontrivial V] [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [G.LocallyFinite] {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t)
  (hm : Measurable (fun t ↦ w (max c t))) (hc : ∀ v, c ≤ ℓ v)
  (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "S" => (fun ω ↦ skeleton g w ℓ ρ (fun e k ↦ χ e k ω))
local notation "H" => (fun ω ↦ jumpHistory g w ℓ ρ (fun e k ↦ χ e k ω))
local notation "X" => (fun ω n ↦ SkeletonState.pos (S ω n))

include hw hm hc hind hlaw

open Classical in
theorem lintegral_record_edge {b : ℕ → ℝ} (hb : ∀ k, 0 < b k)
    (hbound : ∀ k v, G.dist ρ v = k + 1 → w (ℓ v) ≤ b k)
    (T : ℝ) (n : ℕ) (v : V) (j : G.neighborSet v) :
    (∫⁻ ω, if X ω n = v ∧ X ω (n+1) = j.val then ENNReal.ofReal
       (if recordJump G ρ (X ω) n ∧ (S ω (n+1)).time ≤ T then
        (b (G.dist ρ (X ω (n+1)) - 1))⁻¹ else 0) else 0 ∂P) ≤
      ∫⁻ ω, if X ω n = v then
        ENNReal.ofReal (min (S ω (n+1)).time T - min (S ω n).time T) else 0 ∂P := by
  let Hist := Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ)
  let D := fun z : Hist ↦ ∀ i, G.dist ρ (z i).2.1 < G.dist ρ j.val
  let M := b (G.dist ρ j.val - 1)
  let f (p : Hist × ℝ) := ENNReal.ofReal (if D p.1 ∧ p.2 ≤ T then M⁻¹ else 0)
  have hD : MeasurableSet {z | D z} := by
    simp only [D, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i).snd.fst
      (show MeasurableSet {u | G.dist ρ u < G.dist ρ j.val} from
        Set.to_countable _ |>.measurableSet)
  have hf : Measurable f := by
    unfold f
    refine Measurable.ennreal_ofReal (Measurable.ite ?_ measurable_const measurable_const)
    exact (measurable_fst hD).inter (measurableSet_le measurable_snd measurable_const)
  have hrec (ω) (hj : X ω (n+1) = j.val) : recordJump G ρ (X ω) n ↔ D (H ω n) := by
    unfold recordJump
    rw [hj]
    exact ⟨fun h i ↦ h i.val (Nat.le_of_lt_succ i.isLt),
      fun h m hm' ↦ h ⟨m, Nat.lt_succ_of_le hm'⟩⟩
  have hc' := lintegral_jump_compensation_of_measurable hconn hw hm hc ρ χ hind hlaw n v j hf
  refine le_trans (le_of_eq ?_) (le_trans hc'.le ?_)
  · refine lintegral_congr fun ω ↦ ?_
    by_cases h : X ω n = v ∧ X ω (n+1) = j.val
    · rw [ite_eq_left h, ite_eq_left h, hrec ω h.2, h.2]
      by_cases ht : D (H ω n) ∧ (S ω (n+1)).time ≤ T <;> simp only [f, M, ht, ite_false]
    rw [ite_eq_right h, ite_eq_right h]
  refine lintegral_mono fun ω ↦ ?_
  by_cases hv : X ω n = v
  · rw [ite_eq_left hv]
    simp only [hv, true_and]
    refine lintegral_clipped_time (f := fun u ↦ f (H ω n,u) *
      ENNReal.ofReal (w ((S ω n).localTime j))) ?_ ?_
    · intro u
      unfold f
      split
      next h =>
        have hu : ∀ m ≤ n, G.dist ρ (X ω m) < G.dist ρ j.val :=
          fun m hm' ↦ h.1 ⟨m, Nat.lt_succ_of_le hm'⟩
        have hdist : 0 < G.dist ρ j.val := Nat.zero_lt_of_lt (hu n le_rfl)
        have hle : w (ℓ j.val) ≤ M := hbound _ j.val (by omega)
        have hL : (S ω n).localTime j.val = ℓ j.val := by
          rw [skeleton_localTime_eq_sum, Finset.sum_eq_zero, add_zero]
          intro k hk
          apply ite_eq_right
          exact fun he ↦ (hu k (Finset.mem_range.mp hk).le).ne (congrArg (G.dist ρ) he)
        rw [hL, ← ENNReal.ofReal_mul (inv_nonneg.mpr (hb _).le), ENNReal.ofReal_le_one]
        exact (inv_mul_le_iff₀ (hb _)).mpr (by rwa [mul_one])
      simp
    · intro u hu
      simp [f, hu.not_ge]
  simp [hv]

end NonlinearVRJP
