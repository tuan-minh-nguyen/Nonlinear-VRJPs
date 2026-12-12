/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.PositionPath

/-!
# The first visit and the local times of a cut-set

For Proposition 3.3 (`paper/main.tex`, lines 479–485), we identify the first
visit to a vertex set `W` with the corresponding jump of the discrete chain.
We then evaluate the increase of the local times on a finite set `C` at that jump.
The first visit may occur at time zero.
-/

public section

open Filter

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ} (hw : ∀ t, c ≤ t → 0 < w t)
  (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e n, 0 ≤ χ e n)
  (hd : Tendsto (fun n ↦ (skeleton hG w ℓ ρ χ n).time) atTop atTop)
  (hs : StrictMono (fun n ↦ (skeleton hG w ℓ ρ χ n).time))

local notation "S" => skeleton hG w ℓ ρ χ
local notation "X" => position hG w ℓ ρ χ
local notation "L" => localTime hG w ℓ ρ χ

include hw hc hχ hd hs

/-- We identify the first time in `W` with the time of the first index in `W`. -/
theorem first_entry_position_iff (W : Set V) (t : ℝ) :
    (0 ≤ t ∧ X t ∈ W ∧ ∀ s : ℝ, 0 ≤ s → s < t → X s ∉ W) ↔
    ∃ n, t = (S n).time ∧ (S n).pos ∈ W ∧ ∀ m < n, (S m).pos ∉ W := by
  have hpos (n : ℕ) : X (S n).time = (S n).pos :=
    position_between_jumps hw hc hχ le_rfl (hs (Nat.lt_succ_self n))
  have hnn (n : ℕ) : 0 ≤ (S n).time := hs.monotone (Nat.zero_le n)
  constructor
  · rintro ⟨ht, hmem, hbefore⟩
    obtain ⟨n, hl, hu⟩ := exists_holding_interval_right rfl hd ht
    rw [position_between_jumps hw hc hχ hl hu] at hmem
    have he : t = (S n).time := by
      refine le_antisymm (le_of_not_gt fun h ↦ hbefore _ (hnn n) h ?_) hl
      rwa [hpos]
    refine ⟨n, he, hmem, fun m hm ↦ ?_⟩
    rw [← hpos]
    exact hbefore _ (hnn m) ((hs hm).trans_eq he.symm)
  · rintro ⟨n, rfl, hmem, hbefore⟩
    refine ⟨hnn n, (hpos n).symm ▸ hmem, fun s h₀ hlt ↦ ?_⟩
    obtain ⟨m, hl, hu⟩ := exists_holding_interval_right rfl hd h₀
    rw [position_between_jumps hw hc hχ hl hu]
    exact hbefore m (hs.lt_iff_lt.mp (hl.trans_lt hlt))

/-- We can test the event of a visit to `W` at the first index of the chain in `W`. -/
theorem exists_position_mem_iff_first_entry (W : Set V) :
    (∃ t : ℝ, 0 ≤ t ∧ X t ∈ W) ↔
    ∃ n, (S n).pos ∈ W ∧ ∀ m < n, (S m).pos ∉ W := by
  classical
  constructor
  · rintro ⟨t, ht, hmem⟩
    obtain ⟨n, hl, hu⟩ := exists_holding_interval_right rfl hd ht
    rw [position_between_jumps hw hc hχ hl hu] at hmem
    have h : ∃ k, (S k).pos ∈ W := ⟨n, hmem⟩
    exact ⟨Nat.find h, Nat.find_spec h, fun _ hm ↦ Nat.find_min h hm⟩
  · rintro ⟨n, hn⟩
    have h := (first_entry_position_iff hw hc hχ hd hs W (S n).time).mpr ⟨n, rfl, hn⟩
    exact ⟨_, h.1, h.2.1⟩

/-- On the first visit to `W`, we compute the increase of the local times
on `C` directly from the chain at the first index in `W`. -/
theorem exists_first_entry_cut_iff (W : Set V) (C : Finset V) (u : ℝ) :
    (∃ t : ℝ, 0 ≤ t ∧ X t ∈ W ∧ (∀ s : ℝ, 0 ≤ s → s < t → X s ∉ W) ∧
      u < ∑ v ∈ C, (L v t - ℓ v)) ↔
    ∃ n, ((S n).pos ∈ W ∧ ∀ m < n, (S m).pos ∉ W) ∧
      u < ∑ v ∈ C, ((S n).localTime v - ℓ v) := by
  have hsum (n : ℕ) :
      ∑ v ∈ C, (L v (S n).time - ℓ v) = ∑ v ∈ C, ((S n).localTime v - ℓ v) :=
    Finset.sum_congr rfl fun v _ ↦ congrArg (· - ℓ v) (localTime_skeleton_time hw hc hχ n v)
  constructor
  · rintro ⟨t, ht, hmem, hbefore, hu⟩
    obtain ⟨n, rfl, hn⟩ := (first_entry_position_iff hw hc hχ hd hs W t).mp
      ⟨ht, hmem, hbefore⟩
    exact ⟨n, hn, hu.trans_eq (hsum n)⟩
  · rintro ⟨n, hn, hu⟩
    obtain ⟨ht, hmem, hbefore⟩ :=
      (first_entry_position_iff hw hc hχ hd hs W (S n).time).mpr ⟨n, rfl, hn⟩
    exact ⟨_, ht, hmem, hbefore, hu.trans_eq (hsum n).symm⟩

end NonlinearVRJP
