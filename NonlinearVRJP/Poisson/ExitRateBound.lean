/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.OutgoingBalance
import NonlinearVRJP.Construction.LocalTime

/-!
# A linear bound on the integrated jump rates

For Proposition 5.7 (`paper/main.tex`, lines 1460–1493), we estimate the
integrated jump rates at the jump times. When all neighbours have finite
local time, we bound their weights directly. Otherwise, the current vertex
has finite local time by separation. We then compare departures with arrivals
using the convergence of the clock averages. We allow the constant in the
linear bound to depend on the clock sequences.
-/

public section

open SimpleGraph Finset Filter Topology
open scoped ENNReal

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ} {c : ℝ}

local notation "S" => skeleton hG w ℓ ρ χ
local notation "L" => totalLocalTime hG w ℓ ρ χ

variable (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
  (hc : ∀ v, c ≤ ℓ v) (hpos : ∀ v, 0 < ℓ v) (hχ : ∀ e k, 0 ≤ χ e k)
  (havg : ∀ e, Tendsto (fun m : ℕ ↦ (∑ k ∈ range m, χ e k) / m) atTop (𝓝 1))
  (hsep : ∀ i j, G.Adj i j → totalLocalTime hG w ℓ ρ χ i = ⊤ →
    totalLocalTime hG w ℓ ρ χ j ≠ ⊤)

include hw hm hc hpos hχ havg hsep

/-- We bound the accumulated rates of jumps from `i` at all sufficiently
late jump times on any locally finite graph. -/
theorem eventually_outgoingRate_le_time (i : V) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, outgoingRate i χ (S n) ≤ C * (1 + (S n).time) := by
  have := (hG i).to_subtype
  have htime (n : ℕ) : 0 ≤ (S n).time := monotone_skeleton_time hw hc hχ (Nat.zero_le n)
  have hlow (n : ℕ) (v : V) : ℓ v ≤ (S n).localTime v :=
    (admissible_skeleton hw hc hχ n).2 v
  have hupp (n : ℕ) (v : V) : (S n).localTime v ≤ ℓ v + (S n).time := by
    rw [← localTime_skeleton_time hw hc hχ n v]
    exact (localTime_mem_Icc hw hc hχ v (htime n)).2
  by_cases h : ∃ j : G.neighborSet i, L j = ⊤
  · obtain ⟨j, hj⟩ := h
    have hi := hsep j i (show G.Adj i j from j.2).symm hj
    obtain ⟨M, hM⟩ := (totalLocalTime_ne_top_iff _).mp hi
    have hcM : c ≤ M := ((hc i).trans (hlow 0 i)).trans (hM (Set.mem_range_self 0))
    have hY : Tendsto (fun n ↦ neighbourTime G i (S n)) atTop atTop := by
      refine tendsto_atTop_atTop_of_monotone' (monotone_neighbourTime hw hc hχ i) ?_
      rintro ⟨B, hB⟩
      refine (totalLocalTime_ne_top_iff _).mpr ⟨B, ?_⟩ hj
      rintro _ ⟨n, rfl⟩
      refine le_trans ?_ (hB (Set.mem_range_self n))
      exact single_le_sum (f := fun v : G.neighborSet i ↦ (S n).localTime v)
        (fun v _ ↦ (hpos v).le.trans (hlow n v)) (mem_univ j)
    let A := ∑ v : G.neighborSet i, (1 + ℓ v)
    have hA : 0 < A := sum_pos (fun v _ ↦ add_pos zero_lt_one (hpos v)) univ_nonempty
    have hB : 0 < 8 * w M := mul_pos (by norm_num) (hw M hcM)
    refine ⟨8 * w M * A, mul_pos hB hA, ?_⟩
    filter_upwards [eventually_outgoingRate_le hw hm hc hpos hχ havg i hY] with n hn
    have hY' : neighbourTime G i (S n) ≤ A * (1 + (S n).time) := by
      unfold neighbourTime A
      rw [sum_mul]
      refine sum_le_sum fun v _ ↦ (hupp n v).trans ?_
      linarith only [mul_nonneg (hpos v).le (htime n)]
    have hwi : w ((S n).localTime i) ≤ w M :=
      hm ((hc i).trans (hlow n i)) hcM (hM (Set.mem_range_self n))
    refine ((monotone_outgoingRate hw hc hχ i (Nat.le_succ n)).trans hn).trans ?_
    rw [mul_assoc (8 * w M)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hwi (by norm_num)) hY'
      (neighbourTime_pos hw hc hχ hpos i n).le hB.le
  · have hf (v : G.neighborSet i) := (totalLocalTime_ne_top_iff (hG := hG) (w := w)
      (ℓ := ℓ) (ρ := ρ) (χ := χ) v).mp (fun hv ↦ h ⟨v, hv⟩)
    choose M hM using fun v : G.neighborSet i ↦ (show ∃ B, ∀ n, (S n).localTime v ≤ B from by
      obtain ⟨B, hB⟩ := hf v
      exact ⟨B, fun n ↦ hB (Set.mem_range_self n)⟩)
    have hcM (v : G.neighborSet i) : c ≤ M v := ((hc v).trans (hlow 0 v)).trans (hM v 0)
    refine ⟨∑ v, w (M v), sum_pos (fun v _ ↦ hw _ (hcM v)) univ_nonempty,
      Eventually.of_forall fun n ↦ ?_⟩
    rw [outgoingRate, sum_mul]
    refine sum_le_sum fun v _ ↦ ?_
    refine (skeleton_consumed_comparison hw hm hc hχ (G.dartOfNeighborSet i v) n).2.trans ?_
    have hweight : w ((S n).localTime v) ≤ w (M v) :=
      hm ((hc v).trans (hlow n v)) (hcM v) (hM v n)
    have hdiff : (S n).localTime i - ℓ i ≤ 1 + (S n).time := by linarith only [hupp n i]
    exact mul_le_mul hweight hdiff (sub_nonneg.mpr (hlow n i)) (hw _ (hcM v)).le

/-- The sum over all directed edges grows at most linearly in elapsed time. -/
theorem eventually_sum_outgoingRate_le [Fintype V] :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      (∑ i, outgoingRate i χ (S n)) ≤ C * (1 + (S n).time) := by
  have : Nonempty V := ⟨ρ⟩
  choose C hC he using eventually_outgoingRate_le_time hw hm hc hpos hχ havg hsep
  refine ⟨∑ i, C i, sum_pos (fun i _ ↦ hC i) univ_nonempty, ?_⟩
  filter_upwards [eventually_all.mpr he] with n hn
  rw [sum_mul]
  exact sum_le_sum fun i _ ↦ hn i

end NonlinearVRJP
