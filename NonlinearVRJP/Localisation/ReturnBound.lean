/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.NeighbourTimes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import NonlinearVRJP.Localisation.OutgoingBalance
import NonlinearVRJP.Localisation.WeightedIncrements

/-!
# Returns from a vertex of finite local time

For Proposition 5.11 (`paper/main.tex`, lines 1918–1944), we estimate the number of
jumps from a vertex of finite local time back to one neighbour. We compare the
rate towards this neighbour with the largest rate out of the vertex. We then sum
the increments of the integrated rate, using the sum of the neighbouring local
times at the beginning of the interval.
-/

public section

noncomputable section

open SimpleGraph Finset Filter Topology
open scoped ENNReal

namespace NonlinearVRJP

variable {c β C r : ℝ} {w : ℝ → ℝ}

private lemma return_weight_le (hw : ∀ t, c ≤ t → 0 < w t) (hβ : 1 < β) (hC : 0 < C)
    (hscale : ∀ t, c ≤ t → ∀ q : ℝ, 0 < q → q ≤ r → c ≤ q * t →
      w (q * t) ≤ C * q ^ β * w t)
    {x y z d : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hd : 0 < d)
    (hcx : c ≤ x) (hcz : c ≤ z) (hlarge : y ≤ d * z) (hsmall : d * x ≤ r * y) :
    y ^ β * w x ≤ C * (d * x) ^ β * w z := by
  have hratio : x / z ≤ d * x / y := by
    rw [div_le_div_iff₀ hz hy]
    linarith only [mul_le_mul_of_nonneg_left hlarge hx.le]
  have h := hscale z hcz (x / z) (div_pos hx hz)
    (hratio.trans ((div_le_iff₀ hy).mpr hsmall)) (by rwa [div_mul_cancel₀ _ hz.ne'])
  rw [div_mul_cancel₀ _ hz.ne'] at h
  have hr := Real.rpow_le_rpow (div_pos hx hz).le hratio (zero_le_one.trans hβ.le)
  have hle := h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hC.le)
    (hw _ hcz).le)
  rw [Real.div_rpow (mul_pos hd hx).le hy.le, ← mul_div_assoc, div_mul_eq_mul_div,
    le_div_iff₀ (Real.rpow_pos_of_pos hy _), mul_comm] at hle
  exact hle

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ z, (G.neighborSet z).Nonempty} {ℓ : V → ℝ} {ρ : V}
  {χ : G.Dart → ℕ → ℝ}
  (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
  (hc : ∀ z, c ≤ ℓ z) (hpos : ∀ z, 0 < ℓ z)
  (hχ : ∀ e k, 0 ≤ χ e k)
  (havg : ∀ e, Tendsto (fun m : ℕ ↦ (∑ k ∈ range m, χ e k) / m) atTop (𝓝 1))
  (hβ : 1 < β) (hC : 0 < C) (hr : 0 < r)
  (hscale : ∀ t, c ≤ t → ∀ q : ℝ, 0 < q → q ≤ r → c ≤ q * t →
    w (q * t) ≤ C * q ^ β * w t)

local notation "S" => skeleton hG w ℓ ρ χ

include hw hm hc hpos hχ havg hβ hC hr hscale in
private lemma eventually_return_consumed_le (e : G.Dart)
    (hi : totalLocalTime hG w ℓ ρ χ e.fst = ⊤) (hv : totalLocalTime hG w ℓ ρ χ e.snd ≠ ⊤) :
    ∃ K : ℝ, ∀ᶠ m in atTop, ∀ n ≥ m, ∀ x : ℝ, 0 < x →
      (∀ k, m ≤ k → k < n → (S k).localTime e.fst ≤ x) →
      (G.degree e.snd : ℝ) * x ≤ r * neighbourTime G e.snd (S m) →
      (S n).consumed χ e.symm - (S m).consumed χ e.symm ≤
        K * x ^ β * neighbourTime G e.snd (S m) ^ (1 - β) := by
  let d := (G.degree e.snd : ℝ)
  let Y := fun k ↦ neighbourTime G e.snd (S k)
  let A := fun k ↦ outgoingRate e.snd χ (S k)
  let H := fun k ↦ (S k).consumed χ e.symm
  have hd : 0 < d := Nat.cast_pos.mpr e.adj.degree_pos_right
  have hY : Monotone Y := monotone_neighbourTime hw hc hχ e.snd
  have hYpos : ∀ k, 0 < Y k := neighbourTime_pos hw hc hχ hpos e.snd
  have hA : ∀ k, 0 ≤ A k := outgoingRate_nonneg hw hc hχ e.snd
  have hL (k) := (admissible_skeleton (hG := hG) (ρ := ρ) hw hc hχ k).2
  have hbase (k) (v : V) : c ≤ (S k).localTime v := (hc v).trans (hL k v)
  have hYtop : Tendsto Y atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone' hY ?_
    rintro ⟨B, hB⟩
    refine (totalLocalTime_ne_top_iff _).mpr ⟨B, ?_⟩ hi
    rintro _ ⟨k, rfl⟩
    refine le_trans ?_ (hB (Set.mem_range_self k))
    exact single_le_sum (f := fun j : G.neighborSet e.snd ↦ (S k).localTime j)
      (fun j _ ↦ (hpos j).le.trans (hL k j)) (mem_univ ⟨e.fst, e.adj.symm⟩)
  have hstep (k : ℕ) : H (k + 1) - H k =
      w ((S k).localTime e.fst) * ((S (k+1)).localTime e.snd - (S k).localTime e.snd) := by
    unfold H
    rw [skeleton_succ, SkeletonState.consumed_step hG χ hw hc
      (admissible_skeleton hw hc hχ k), add_sub_cancel_left]
    rfl
  have hdiff (k : ℕ) : 0 ≤ (S (k+1)).localTime e.snd - (S k).localTime e.snd :=
    sub_nonneg.mpr (monotone_skeleton_localTime hw hc hχ e.snd (Nat.le_succ k))
  have hH : Monotone H := by
    refine monotone_nat_of_le_succ fun k ↦ sub_nonneg.mp ?_
    rw [hstep]
    exact mul_nonneg (hw _ (hbase k _)).le (hdiff k)
  obtain ⟨M, hM⟩ := (totalLocalTime_ne_top_iff _).mp hv
  have hcM := (hbase 0 e.snd).trans (hM (Set.mem_range_self 0))
  have hD : 0 < 8 * w M := mul_pos (by norm_num) (hw M hcM)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_outgoingRate_le hw hm hc hpos hχ havg e.snd hYtop)
  refine ⟨C * d ^ β * (8 * w M) * (2 / (1 - (2 : ℝ) ^ (1 - β))), ?_⟩
  filter_upwards [eventually_ge_atTop N] with m hmN
  intro n hmn x hx hxs hsmall
  have hF : 0 < C * (d * x) ^ β := by positivity
  have hinc (k) (hmk : m ≤ k) (hkn : k < n) :
      Y k ^ β * (H (k+1) - H k) ≤ C * (d * x) ^ β * (A (k+1) - A k) := by
    obtain ⟨j, hj⟩ := exists_neighbourTime_le_degree_mul hG e.snd (S k)
    have hjp := (hpos j).trans_le (hL k j)
    have hcx := (hbase k e.fst).trans (hxs k hmk hkn)
    have hratio : d * x ≤ r * Y k :=
      hsmall.trans (mul_le_mul_of_nonneg_left (hY hmk) hr.le)
    have hle := return_weight_le hw hβ hC hscale hx (hYpos k) hjp hd hcx (hbase k j) hj hratio
    have hwk := hm (hbase k e.fst) hcx (hxs k hmk hkn)
    have hw' := (mul_le_mul_of_nonneg_left hwk (Real.rpow_pos_of_pos (hYpos k) β).le).trans hle
    rw [hstep, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hw' (hdiff k)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_localTime_sub_le_outgoingRate_sub hw hc hχ e.snd k j) hF.le
  have hcap (k) (hmk : m ≤ k) (_ : k < n) (_ : H k < H (k+1)) :
      A (k + 1) ≤ 8 * w M * Y k := by
    have hwk := hm (hbase k e.snd) hcM (hM (Set.mem_range_self k))
    exact (hN k (hmN.trans hmk)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hwk (by norm_num : (0 : ℝ) ≤ 8)) (hYpos k).le)
  refine (weighted_increments_le hβ hF hD hY hYpos hH hA hmn hinc hcap).trans (le_of_eq ?_)
  rw [Real.mul_rpow hd.le hx.le]
  unfold Y
  ring

include hw hm hc hpos hχ havg hβ hC hr hscale in
/-- For a directed edge `e` from a vertex of infinite local time to one of finite
local time, we bound the number of jumps in the reverse direction. The constant
may depend on the edge and the clocks, but is uniform in both endpoints of the
interval and the upper bound `x` on the local time at `e.fst`. -/
theorem eventually_return_jumps_le (e : G.Dart)
    (hi : totalLocalTime hG w ℓ ρ χ e.fst = ⊤) (hv : totalLocalTime hG w ℓ ρ χ e.snd ≠ ⊤) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ m in atTop, ∀ n ≥ m, ∀ x : ℝ, 0 < x →
      (∀ k, m ≤ k → k < n → (S k).localTime e.fst ≤ x) →
      (G.degree e.snd : ℝ) * x ≤ r * neighbourTime G e.snd (S m) →
      ((S n).jumps e.symm : ℝ) ≤ B * x ^ β * neighbourTime G e.snd (S m) ^ (1 - β) +
        B * ((S m).jumps e.symm : ℝ) + B := by
  obtain ⟨K, hK⟩ := eventually_return_consumed_le hw hm hc hpos hχ havg hβ hC hr hscale e hi hv
  obtain ⟨E, hE⟩ := exists_clock_error (x := χ e.symm) (havg e.symm)
  let B := max (2 * K) (max 4 (3 * E))
  have hBK : 2 * K ≤ B := le_max_left _ _
  have hB4 : 4 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBE : 3 * E ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, lt_of_lt_of_le (by norm_num) hB4, ?_⟩
  filter_upwards [hK] with m hmK
  intro n hmn x hx hxs hsmall
  have hl := (skeleton_consumed_bounds (hG := hG) (ρ := ρ) hw hc hχ e.symm n).1
  have hu := (skeleton_consumed_bounds (hG := hG) (ρ := ρ) hw hc hχ e.symm m).2
  have hY := neighbourTime_pos (hG := hG) (ρ := ρ) hw hc hχ hpos e.snd m
  have hterm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hBK (Real.rpow_pos_of_pos hx β).le)
    (Real.rpow_pos_of_pos hY (1 - β)).le
  have hcount := mul_le_mul_of_nonneg_right hB4 (Nat.cast_nonneg (α := ℝ) ((S m).jumps e.symm))
  linarith only [hl, hu, (hE ((S n).jumps e.symm)).1, (hE ((S m).jumps e.symm)).2,
    hmK n hmn x hx hxs hsmall, hterm, hcount, hBE]

end NonlinearVRJP
