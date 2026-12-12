/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.EdgeClocks
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Local times on the first visit to a vertex or one of its neighbours

For the confinement argument of `paper/main.tex`, lines 393–398 and 537–576,
we consider the first entry into the ball of radius one about `v`. Before this
entry the walk has never crossed any edge pointing into that ball. At entry,
we may have just used the entire first clock on one such edge, but we have
used no part of its second clock.
-/

public section

open SimpleGraph Finset

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V}

private lemma exists_adj_in_star (hconn : G.Connected) {v z : V} (hne : z ≠ v)
    (hz : G.dist v z ≤ 2) : ∃ u, G.Adj z u ∧ (u = v ∨ G.Adj v u) := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist z v
  rw [dist_comm] at hz
  have hlen := hp.le.trans hz
  cases p with
  | nil => exact (hne rfl).elim
  | cons h q =>
    refine ⟨_, h, ?_⟩
    cases q with
    | nil => exact Or.inl rfl
    | cons h' r =>
      cases r with
      | nil => exact Or.inr h'.symm
      | cons _ _ => simp only [Walk.length_cons] at hlen; omega

variable [G.LocallyFinite] {hG : ∀ z, (G.neighborSet z).Nonempty}
  {w : ℝ → ℝ} {ℓ : V → ℝ} {ρ : V} {χ : G.Dart → ℕ → ℝ} {c I A : ℝ}

local notation "S" => skeleton hG w ℓ ρ χ

private lemma consumed_le_first_clock (hw : ∀ t, c ≤ t → 0 < w t)
    (hc : ∀ z, c ≤ ℓ z) (hχ : ∀ e i, 0 ≤ χ e i) (e : G.Dart) (n : ℕ)
    (h : ∀ i < n, (S i).pos ≠ e.snd) :
    (S n).consumed χ e ≤ χ e 0 := by
  classical
  cases n with
  | zero => simpa [SkeletonState.consumed, SkeletonState.init] using hχ e 0
  | succ n =>
    have hj : (S n).jumps e = 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [skeleton_jumps_succ, ite_eq_right (not_and_of_not_right _
          (h (n+1) (Nat.lt_succ_self _)).symm)]
        exact ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
    by_cases he : e.fst = (S n).pos ∧ e.snd = (S (n+1)).pos
    · rw [skeleton_succ_pos] at he
      rw [skeleton_succ]
      simp only [SkeletonState.consumed, SkeletonState.step, ite_eq_left he.1,
        ite_eq_left he.2, ite_eq_left he, hj, sum_range_succ, add_sub_cancel_right]
      simp
    · have hu := (skeleton_consumed_bounds (hG := hG) (ρ := ρ) hw hc hχ e (n+1)).2
      rw [skeleton_jumps_succ, ite_eq_right he, hj] at hu
      simpa using hu

/-- Either the first entry into the ball of radius one around `v` occurs with
all local times in the ball of radius two at most `I + A / w c`, or we have
visited a vertex in the larger ball with a first outgoing clock greater than `A`. -/
theorem first_star_cover (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t)
    (hm : MonotoneOn w (Set.Ici c)) (hc : ∀ z, c ≤ ℓ z) (hχ : ∀ e i, 0 ≤ χ e i)
    (hI : ∀ y, ℓ y ≤ I) (hA : 0 ≤ A) (v : V) (N : ℕ)
    (hhit : ∃ n ≤ N, (S n).pos = v) :
    (∃ n ≤ N, ((S n).pos = v ∨ G.Adj v (S n).pos) ∧
      (∀ i < n, (S i).pos ≠ v ∧ ¬ G.Adj v (S i).pos) ∧
      ∀ z, G.dist v z ≤ 2 → (S n).localTime z ≤ I + A / w c) ∨
    ∃ y, G.dist v y ≤ 2 ∧ (∃ n ≤ N, (S n).pos = y) ∧
      ∃ e : G.Dart, e.fst = y ∧ A < χ e 0 := by
  classical
  obtain ⟨m, hmN, hmpos⟩ := hhit
  have hex : ∃ n, (S n).pos = v ∨ G.Adj v (S n).pos := ⟨m, Or.inl hmpos⟩
  let n := Nat.find hex
  have hn : n ≤ N := (Nat.find_min' hex (Or.inl hmpos)).trans hmN
  have hpre (i : ℕ) (hi : i < n) : (S i).pos ≠ v ∧ ¬ G.Adj v (S i).pos :=
    not_or.mp (Nat.find_min hex hi)
  by_cases hL : ∀ z, G.dist v z ≤ 2 → (S n).localTime z ≤ I + A / w c
  · exact Or.inl ⟨n, hn, Nat.find_spec hex, hpre, hL⟩
  right
  push Not at hL
  obtain ⟨z, hz, hlarge⟩ := hL
  have hwc := hw c le_rfl
  have hvisit : ∃ i < n, (S i).pos = z := by
    by_contra! hno
    have heq : (S n).localTime z = ℓ z := by
      rw [skeleton_localTime_eq_sum, Finset.sum_eq_zero, add_zero]
      exact fun i hi ↦ ite_eq_right (hno i (mem_range.mp hi))
    rw [heq] at hlarge
    exact hlarge.not_ge ((hI z).trans (le_add_of_nonneg_right (div_nonneg hA hwc.le)))
  obtain ⟨i, hi, hiz⟩ := hvisit
  obtain ⟨u, hzu, hu⟩ := exists_adj_in_star hconn (hiz ▸ (hpre i hi).1) hz
  let e : G.Dart := ⟨(z, u), hzu⟩
  have hno (k : ℕ) (hk : k < n) : (S k).pos ≠ e.snd := by
    change (S k).pos ≠ u
    rintro rfl
    exact (not_or.mpr (hpre k hk)) hu
  have hclock : w c * ((S n).localTime z - ℓ z) ≤ χ e 0 :=
    (skeleton_consumed_comparison hw hm hc hχ e n).1.trans
      (consumed_le_first_clock hw hc hχ e n hno)
  refine ⟨z, hz, ⟨i, hi.le.trans hn, hiz⟩, e, rfl, lt_of_lt_of_le ?_ hclock⟩
  rw [mul_comm, ← div_lt_iff₀ hwc]
  linarith [hI z]

end NonlinearVRJP
