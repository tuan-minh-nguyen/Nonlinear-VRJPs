/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.NeighbourTimes
public import NonlinearVRJP.Construction.LocalTime

/-!
# The comparison of local times between jumps

For Proposition 5.9 (`paper/main.tex`, lines 1619–1627), we extend the
comparison at all sufficiently late jump times to all sufficiently large
real times. On each holding interval at least one side is constant.
-/

public section

open SimpleGraph Finset Filter

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ} {c : ℝ}

local notation "S" => skeleton hG w ℓ ρ χ

private lemma exists_holding_interval {τ : ℕ → ℝ} (hm : Monotone τ)
    (ht : Tendsto τ atTop atTop) {N : ℕ} {t : ℝ} (h : τ N ≤ t) :
    ∃ n ≥ N, τ n ≤ t ∧ t < τ (n + 1) := by
  classical
  have hex : ∃ n, t < τ n := (ht.eventually (eventually_gt_atTop t)).exists
  have hlt : t < τ (Nat.find hex) := Nat.find_spec hex
  have hN : N < Nat.find hex := lt_of_not_ge fun hle ↦ hlt.not_ge ((hm hle).trans h)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt hN))
  rw [hn] at hlt hN
  exact ⟨n, Nat.le_of_lt_succ hN, le_of_not_gt (Nat.find_min hex (by rw [hn]; exact n.lt_succ_self)),
    hlt⟩

/-- An eventual lower bound for the local time at `i` relative to the sum at
its neighbours holds also between jumps, provided the jump times diverge. -/
theorem eventually_mul_sum_localTime_le (hw : ∀ t, c ≤ t → 0 < w t)
    (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e k, 0 ≤ χ e k) (i : V) {ε : ℝ} (hε : 0 ≤ ε)
    (ht : Tendsto (fun n ↦ (S n).time) atTop atTop)
    (h : ∀ᶠ n in atTop, ε * neighbourTime G i (S n) ≤ (S n).localTime i) :
    ∀ᶠ t in atTop, ε * (∑ j : G.neighborSet i, localTime hG w ℓ ρ χ j t) ≤
      localTime hG w ℓ ρ χ i t := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (S N).time] with t htN
  obtain ⟨n, hn, hleft, hright⟩ :=
    exists_holding_interval (monotone_skeleton_time hw hc hχ) ht htN
  have hbound (v : V) :
      (S n).localTime v ≤ localTime hG w ℓ ρ χ v t ∧
      localTime hG w ℓ ρ χ v t ≤ (S (n + 1)).localTime v := by
    rw [← localTime_skeleton_time hw hc hχ, ← localTime_skeleton_time hw hc hχ]
    exact ⟨sub_nonneg.mp (localTime_sub_mem_Icc hw hc hχ v hleft).1,
      sub_nonneg.mp (localTime_sub_mem_Icc hw hc hχ v hright.le).1⟩
  have hu : (∑ j : G.neighborSet i, localTime hG w ℓ ρ χ j t) ≤
      neighbourTime G i (S (n + 1)) := sum_le_sum fun j _ ↦ (hbound j).2
  refine (mul_le_mul_of_nonneg_left hu hε).trans (le_trans ?_ (hbound i).1)
  by_cases hlt : (S n).localTime i < (S (n + 1)).localTime i
  · rw [neighbourTime_succ_eq_of_lt i n hlt]
    exact hN n hn
  · exact (hN (n + 1) (hn.trans (Nat.le_succ _))).trans (le_of_not_gt hlt)

end NonlinearVRJP
