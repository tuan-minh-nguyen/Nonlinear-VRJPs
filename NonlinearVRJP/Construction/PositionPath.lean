/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.Occupation
public import Mathlib.Topology.Order.Cadlag

/-!
# Sample paths of the vertex-reinforced jump process

For Proposition 2.1 (`paper/main.tex`, lines 99–101 and 271–275), we
prove that the path is càdlàg if the jump times diverge. When the
holding times are positive, its jumps occur precisely at the strictly
positive jump times of the construction and join adjacent vertices.
-/

public section

open Filter Topology Set SimpleGraph

namespace NonlinearVRJP

/-- The holding interval to the left of a positive observation time. -/
theorem exists_holding_interval_left {τ : ℕ → ℝ} (hτ : τ 0 = 0)
    (htend : Tendsto τ atTop atTop) {s : ℝ} (hs : 0 < s) :
    ∃ n, τ n < s ∧ s ≤ τ (n + 1) := by
  have hex : ∃ n, s ≤ τ n := (htend.eventually (eventually_ge_atTop s)).exists
  have hpos := (Nat.find_pos hex).mpr (show ¬s ≤ τ 0 by rwa [hτ, not_le])
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  exact ⟨n, lt_of_not_ge (Nat.find_min hex (by rw [hn]; exact n.lt_succ_self)),
    by simpa only [hn] using Nat.find_spec hex⟩

/-- The holding interval containing a nonnegative observation time. -/
theorem exists_holding_interval_right {τ : ℕ → ℝ} (hτ : τ 0 = 0)
    (htend : Tendsto τ atTop atTop) {s : ℝ} (hs : 0 ≤ s) :
    ∃ n, τ n ≤ s ∧ s < τ (n + 1) := by
  have hex : ∃ n, s < τ n := (htend.eventually (eventually_gt_atTop s)).exists
  have hpos := (Nat.find_pos hex).mpr (show ¬s < τ 0 by rwa [hτ, not_lt])
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  exact ⟨n, le_of_not_gt (Nat.find_min hex (by rw [hn]; exact n.lt_succ_self)),
    by simpa only [hn] using Nat.find_spec hex⟩

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ} (hw : ∀ t, c ≤ t → 0 < w t)
  (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e n, 0 ≤ χ e n)
  (hd : Tendsto (fun n ↦ (skeleton hG w ℓ ρ χ n).time) atTop atTop)
  (hs : StrictMono (fun n ↦ (skeleton hG w ℓ ρ χ n).time))

local notation "S" => skeleton hG w ℓ ρ χ
local notation "X" => position hG w ℓ ρ χ

include hw hc hχ

private lemma position_of_neg {t : ℝ} (ht : t < 0) : X t = ρ := by
  unfold position
  refine dite_eq_right ?_
  rintro ⟨n, hn, -⟩
  exact ht.not_ge (le_trans (monotone_skeleton_time hw hc hχ (Nat.zero_le n)) hn)

variable [TopologicalSpace V]

private lemma tendsto_position_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    Tendsto X (𝓝[<] t) (𝓝 ρ) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (position_of_neg hw hc hχ ((show u < t from hu).trans_le ht)).symm

private lemma tendsto_position_before {n : ℕ} {t : ℝ}
    (hl : (S n).time < t) (hu : t ≤ (S (n+1)).time) :
    Tendsto X (𝓝[<] t) (𝓝 (S n).pos) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hl] with u h
  exact (position_between_jumps hw hc hχ h.1.le (h.2.trans_le hu)).symm

include hd in
/-- For the càdlàg assertion alone we permit zero holding times. -/
theorem isCadlag_position : IsCadlag X := by
  constructor
  · intro t
    rcases lt_or_ge t 0 with ht | ht
    · refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (position_of_neg hw hc hχ ht)
      filter_upwards [Ioo_mem_nhdsGT ht] with u hu
      exact position_of_neg hw hc hχ hu.2
    obtain ⟨n, hl, hu⟩ := exists_holding_interval_right rfl hd ht
    refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (position_between_jumps hw hc hχ hl hu)
    filter_upwards [Ioo_mem_nhdsGT hu] with u h
    exact position_between_jumps hw hc hχ (hl.trans h.1.le) h.2
  · intro t
    rcases le_or_gt t 0 with ht | ht
    · exact ⟨ρ, tendsto_position_of_nonpos hw hc hχ ht⟩
    obtain ⟨n, hl, hu⟩ := exists_holding_interval_left rfl hd ht
    exact ⟨_, tendsto_position_before hw hc hχ hl hu⟩

variable [T2Space V]

include hs in
/-- At a positive jump time we recover both endpoints of the jump. -/
theorem position_at_jump (n : ℕ) :
    Function.leftLim X (S (n+1)).time = (S n).pos ∧ X (S (n+1)).time = (S (n+1)).pos :=
  ⟨leftLim_eq_of_tendsto (tendsto_position_before hw hc hχ (hs (Nat.lt_succ_self n)) le_rfl),
    position_between_jumps hw hc hχ le_rfl (hs (Nat.lt_succ_self (n+1)))⟩

include hs hd in
/-- At each real time the path is continuous from the left or jumps to a
neighbour. The latter occurs exactly at times τₙ₊₁. -/
theorem position_jump_iff (t : ℝ) :
    (Function.leftLim X t ≠ X t ↔ ∃ n : ℕ, t = (S (n+1)).time) ∧
    (Function.leftLim X t ≠ X t → G.Adj (Function.leftLim X t) (X t)) := by
  have hedge (n : ℕ) : G.Adj (Function.leftLim X (S (n+1)).time) (X (S (n+1)).time) := by
    obtain ⟨hl, hr⟩ := position_at_jump hw hc hχ hs n
    rw [hl, hr]
    exact adj_skeleton_pos_succ hG w ℓ ρ χ n
  have hex (h : Function.leftLim X t ≠ X t) : ∃ n : ℕ, t = (S (n+1)).time := by
    rcases le_or_gt t 0 with ht | ht
    · have hl := leftLim_eq_of_tendsto (tendsto_position_of_nonpos (hG := hG) (ρ := ρ) hw hc hχ ht)
      refine False.elim (h (hl.trans ?_))
      rcases ht.eq_or_lt with rfl | hneg
      · exact (position_between_jumps hw hc hχ (n := 0) le_rfl (hs (Nat.lt_succ_self 0))).symm
      · exact (position_of_neg hw hc hχ hneg).symm
    obtain ⟨n, hl, hu⟩ := exists_holding_interval_left rfl hd ht
    refine ⟨n, hu.eq_or_lt.resolve_right fun hlt ↦ h ?_⟩
    exact (leftLim_eq_of_tendsto (tendsto_position_before hw hc hχ hl hu)).trans
      (position_between_jumps hw hc hχ hl.le hlt).symm
  refine ⟨⟨hex, ?_⟩, ?_⟩
  · rintro ⟨n, rfl⟩
    exact (hedge n).ne
  · intro h
    obtain ⟨n, rfl⟩ := hex h
    exact hedge n

end NonlinearVRJP
