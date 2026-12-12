/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.HoldingDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Increments on a holding interval

For Proposition 5.1(a) (`paper/main.tex`, lines 874–888 and 897–924),
we integrate the derivative up to the next jump. We add the increment
at the jump precisely when it lies in the observation interval (s,t].
-/

public section

noncomputable section

open Filter MeasureTheory Set

namespace NonlinearVRJP

private lemma integral_holding_interval {s t a b : ℝ} (hst : s ≤ t)
    (f : ℝ → ℝ) :
    (∫ u in Ioc s t, if a ≤ u ∧ u < b then f u else 0) =
      (∫ u in max a (min s b)..max a (min t b), f u) := by
  have hle : max a (min s b) ≤ max a (min t b) := max_le_max le_rfl (min_le_min hst le_rfl)
  have hset : Ioc s t ∩ Ioc a b = Ioc (max a (min s b)) (max a (min t b)) := by
    ext u
    simp only [mem_inter_iff, mem_Ioc, max_lt_iff, le_max_iff, min_lt_iff, le_min_iff]
    grind
  have hi : (fun u ↦ if a ≤ u ∧ u < b then f u else 0) = (Ico a b).indicator f := by
    funext u
    by_cases h : u ∈ Ico a b
    · exact (ite_eq_left h).trans (indicator_of_mem h f).symm
    · exact (ite_eq_right h).trans (indicator_of_notMem h f).symm
  rw [hi, setIntegral_indicator measurableSet_Ico, intervalIntegral.integral_of_le hle, ← hset]
  apply setIntegral_congr_set
  exact Filter.EventuallyEqSet.inter (by rfl) Ico_ae_eq_Ioc

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [G.LocallyFinite] [DecidableRel G.Adj] {hG : ∀ v, (G.neighborSet v).Nonempty}
  {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ} {ρ : V} {χ : G.Dart → ℕ → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
  (hχ : ∀ e n, 0 ≤ χ e n) (hC : ContDiffOn ℝ 1 w (Ici c))
  (htend : Tendsto (fun n ↦ (skeleton hG w ℓ ρ χ n).time) atTop atTop)
  (hstrict : StrictMono (fun n ↦ (skeleton hG w ℓ ρ χ n).time))

local notation "S" => skeleton hG w ℓ ρ χ
local notation "X" => position hG w ℓ ρ χ
local notation "P" => pairProcess hG c w ℓ ρ χ
local notation "F" => pairAt hG c w ℓ ρ χ
local notation "J" => pairJump hG c w ℓ ρ χ

include hconn hw hc hχ hC htend in
/-- Integration of the continuous extension with the position fixed at
the vertex occupied just after the n-th jump. -/
theorem pairAt_sub_holding (i j : V) (sq : Bool) {n : ℕ} {x y : ℝ}
    (hlo : (S n).time ≤ x) (hxy : x ≤ y) (hhi : y ≤ (S (n+1)).time) :
    F i j sq (S n).pos y - F i j sq (S n).pos x =
      -(∑ a : G.neighborSet (S n).pos, (∫ u in x..y,
        J i j sq (S n).pos a.val u * w ((S n).localTime a.val))) := by
  have h0 : 0 ≤ (S n).time := monotone_skeleton_time hw hc hχ (Nat.zero_le n)
  have hsub : Icc x y ⊆ Ici 0 := fun _ hu ↦ (h0.trans hlo).trans hu.1
  let f := fun (a : G.neighborSet (S n).pos) u ↦
    J i j sq (S n).pos a.val u * w ((S n).localTime a.val)
  have hf (a) : ContinuousOn (f a) (Icc x y) :=
    ((continuousOn_pairJump hconn hw hc hχ hC htend i j sq _ _).mul_const _).mono hsub
  have hcont := (continuousOn_pairAt hconn hw hc hχ hC htend i j sq (S n).pos).mono hsub
  have hsum : ContinuousOn (fun u ↦ ∑ a, f a u) (Icc x y) :=
    continuousOn_finsetSum _ fun a _ ↦ hf a
  have hd (u) (hu : u ∈ Ioo x y) :
      HasDerivAt (F i j sq (S n).pos) (-(∑ a, f a u)) u :=
    hasDerivAt_pairAt_holding hconn hw hc hχ hC htend i j sq
      ⟨hlo.trans_lt hu.1, hu.2.trans_le hhi⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy hcont hd
    (hsum.neg.intervalIntegrable_of_Icc hxy)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_finsetSum
    (f := f) (fun a _ ↦ (hf a).intervalIntegrable_of_Icc hxy)] at h
  exact h.symm

include hw hc hχ hstrict in
private lemma pairProcess_sub_min (i j : V) (sq : Bool) (n : ℕ) (u : ℝ) :
    P i j sq (min u (S (n+1)).time) - P i j sq (min u (S n).time) =
      F i j sq (S n).pos (max (S n).time (min u (S (n+1)).time)) -
        F i j sq (S n).pos (S n).time +
          if (S (n+1)).time ≤ u then J i j sq (S n).pos (S (n+1)).pos (S (n+1)).time
          else 0 := by
  have hlt : (S n).time < (S (n+1)).time := hstrict (Nat.lt_succ_self n)
  have hx (m : ℕ) : X (S m).time = (S m).pos :=
    position_between_jumps hw hc hχ le_rfl (hstrict (Nat.lt_succ_self m))
  rcases lt_or_ge u (S n).time with hu | hu
  · rw [min_eq_left (hu.trans hlt).le, min_eq_left hu.le, max_eq_left hu.le,
      ite_eq_right (hu.trans hlt).not_ge, sub_self, sub_self, add_zero]
  rw [min_eq_right hu, max_eq_right (le_min hu hlt.le), pairProcess_eq_pairAt,
    pairProcess_eq_pairAt, hx n]
  rcases lt_or_ge u (S (n+1)).time with hu' | hu'
  · rw [min_eq_left hu'.le, position_between_jumps hw hc hχ hu hu', ite_eq_right hu'.not_ge,
      add_zero]
  · rw [min_eq_right hu', hx (n+1), ite_eq_left hu', pairJump_eq_sub]
    ring

include hconn hw hc hχ hC htend hstrict in
/-- The contribution of the n-th holding interval to either process on
(s,t]. We count the jump at its right endpoint once. -/
theorem pairProcess_holding_increment (i j : V) (sq : Bool) (n : ℕ) {s t : ℝ}
    (_hs : 0 ≤ s) (hst : s ≤ t) :
    P i j sq (min t (S (n+1)).time) - P i j sq (min s (S (n+1)).time) -
      (P i j sq (min t (S n).time) - P i j sq (min s (S n).time)) =
      (if s < (S (n+1)).time ∧ (S (n+1)).time ≤ t then
        J i j sq (S n).pos (S (n+1)).pos (S (n+1)).time else 0) -
      ∑ a : G.neighborSet (S n).pos, (∫ u in Ioc s t,
        if (S n).time ≤ u ∧ u < (S (n+1)).time then
          J i j sq (S n).pos a.val u * w ((S n).localTime a.val) else 0) := by
  let a := (S n).time
  let b := (S (n+1)).time
  let D := J i j sq (S n).pos (S (n+1)).pos b
  have hab : a ≤ b := (hstrict (Nat.lt_succ_self n)).le
  have hxy : max a (min s b) ≤ max a (min t b) := max_le_max le_rfl (min_le_min hst le_rfl)
  have hdiff := pairAt_sub_holding hconn hw hc hχ hC htend i j sq (n := n)
    (le_max_left _ _) hxy (max_le hab (min_le_right _ _))
  have hJ : (if b ≤ t then D else 0) - (if b ≤ s then D else 0) =
      if s < b ∧ b ≤ t then D else 0 := by
    rcases lt_or_ge s b with h | h
    · simp [h, h.not_ge]
    · simp [h, h.trans hst, h.not_gt]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun (v : G.neighborSet (S n).pos) _ ↦ integral_holding_interval (a := a) (b := b) hst
      (fun u ↦ J i j sq (S n).pos v.val u * w ((S n).localTime v.val)))
  rw [sub_sub_sub_comm, pairProcess_sub_min hw hc hχ hstrict i j sq n t,
    pairProcess_sub_min hw hc hχ hstrict i j sq n s, hsum, ← hJ]
  linear_combination hdiff

end NonlinearVRJP
