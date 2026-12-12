/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.Occupation
public import NonlinearVRJP.Localisation.NeighbourTimes

/-!
# Integrated rate of leaving the current vertex

For Proposition 5.7 (`paper/main.tex`, lines 1456–1487), we sum the processes
`Bᵥ` over all vertices. During each holding interval the local times of the
neighbours of the current vertex stay constant. At every jump time we identify
the integral of the exit rate with the sum of the integrated outgoing rates.
-/

@[expose] public section

noncomputable section

open SimpleGraph Filter MeasureTheory Finset

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- The sum of the jump rates to all neighbours of the current vertex. -/
def exitRate (hG : ∀ v, (G.neighborSet v).Nonempty) (w : ℝ → ℝ) (ℓ : V → ℝ)
    (ρ : V) (χ : G.Dart → ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ j : G.neighborSet (position hG w ℓ ρ χ u), w (localTime hG w ℓ ρ χ j u)

variable {hG : ∀ v, (G.neighborSet v).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ} {c : ℝ}
  (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e k, 0 ≤ χ e k)

local notation "S" => skeleton hG w ℓ ρ χ
local notation "L" => localTime hG w ℓ ρ χ
local notation "R" => exitRate hG w ℓ ρ χ

include hw hc hχ

/-- The rate of leaving the current vertex stays constant up to the next jump. -/
theorem exitRate_between_jumps {n : ℕ} {u : ℝ}
    (hl : (S n).time ≤ u) (hu : u < (S (n+1)).time) :
    R u = ∑ j : G.neighborSet (S n).pos, w ((S n).localTime j) := by
  rw [exitRate, position_between_jumps hw hc hχ hl hu]
  refine sum_congr rfl fun j _ ↦ ?_
  have ha : G.Adj (S n).pos j := j.2
  rw [localTime_between_jumps hw hc hχ hl hu.le, ite_eq_right ha.ne, add_zero]

/-- We may stop the integral at any point of the closed holding interval. -/
theorem integral_exitRate_step {n : ℕ} {t : ℝ}
    (hl : (S n).time ≤ t) (hu : t ≤ (S (n+1)).time) :
    (∫ u in (S n).time..t, R u) =
      (t - (S n).time) * (∑ j : G.neighborSet (S n).pos, w ((S n).localTime j)) := by
  rw [← smul_eq_mul, ← intervalIntegral.integral_const]
  exact intervalIntegral.integral_congr_Ioo_of_le hl fun u h ↦
    exitRate_between_jumps hw hc hχ h.1.le (h.2.trans_le hu)

variable (hcont : ContinuousOn w (Set.Ici c))
  (htend : Tendsto (fun n ↦ (skeleton hG w ℓ ρ χ n).time) atTop atTop)

include hcont htend

/-- We integrate the exit rate on any finite interval starting at zero. -/
theorem intervalIntegrable_exitRate {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable R volume 0 t := by
  refine intervalIntegrable_position hw hc hχ htend ht
    (F := fun i u ↦ ∑ j : G.neighborSet i, w (L j u)) fun i ↦ ?_
  exact continuousOn_finsetSum _ fun j _ ↦
    hcont.comp (lipschitzWith_localTime hw hc hχ j).continuous.continuousOn
      fun u hu ↦ (hc j).trans (localTime_mem_Icc hw hc hχ j hu).1

/-- At each jump time we sum the integrated outgoing rates over the whole graph. -/
theorem integral_exitRate [Fintype V] (n : ℕ) :
    (∫ u in (0 : ℝ)..(S n).time, R u) = ∑ i, outgoingRate i χ (S n) := by
  classical
  have hmono := monotone_skeleton_time (hG := hG) (ρ := ρ) hw hc hχ
  have hInt (k : ℕ) : IntervalIntegrable R volume 0 (S k).time :=
    intervalIntegrable_exitRate hw hc hχ hcont htend (hmono (Nat.zero_le k))
  induction n with
  | zero =>
    simp [skeleton_zero, SkeletonState.init, outgoingRate, SkeletonState.consumed]
  | succ n ih =>
    have he := intervalIntegral.integral_interval_sub_left (hInt (n+1)) (hInt n)
    rw [ih, integral_exitRate_step (t := (S (n+1)).time) hw hc hχ
      (hmono (Nat.le_succ n)) le_rfl] at he
    refine sub_left_inj.mp (he.trans ?_)
    rw [← sum_sub_distrib, sum_eq_single_of_mem (S n).pos (mem_univ _)]
    · rw [outgoingRate_sub_eq_sum hw hc hχ, skeleton_succ_localTime, Function.update_self,
        skeleton_succ_time, add_sub_cancel_left, add_sub_cancel_left, ← sum_mul, mul_comm]
    · intro i _ hi
      rw [outgoingRate_sub_eq_sum hw hc hχ, skeleton_succ_localTime, Function.update_of_ne hi,
        sub_self]
      simp

end NonlinearVRJP
