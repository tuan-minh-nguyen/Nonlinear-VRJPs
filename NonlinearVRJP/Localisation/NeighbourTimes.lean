/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.EdgeClocks

/-!
# Local times at the neighbours of a vertex

For Proposition 5.9 (`paper/main.tex`, lines 1619–1647), we compare the local
time at `i` with the sum over its neighbours. At any step where the local time
at `i` increases, this sum is unchanged. We estimate the integrated outgoing
rate using any one of the neighbours, in particular one with maximal local time.
-/

@[expose] public section

noncomputable section

open SimpleGraph Finset

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- The sum of local times over all neighbours of `i`. -/
def neighbourTime (G : SimpleGraph V) [G.LocallyFinite] (i : V) (s : SkeletonState G) : ℝ :=
  ∑ j : G.neighborSet i, s.localTime j

/-- The sum of integrated rates over the directed edges leaving `i`. -/
def outgoingRate (i : V) (χ : G.Dart → ℕ → ℝ) (s : SkeletonState G) : ℝ :=
  ∑ j : G.neighborSet i, s.consumed χ (G.dartOfNeighborSet i j)

/-- At least one neighbour has local time at least the average over the neighbours. -/
theorem exists_neighbourTime_le_degree_mul (hG : ∀ v, (G.neighborSet v).Nonempty)
    (i : V) (s : SkeletonState G) :
    ∃ j : G.neighborSet i, neighbourTime G i s ≤ (G.degree i : ℝ) * s.localTime j := by
  have := (hG i).to_subtype
  obtain ⟨j, _, hj⟩ := univ.exists_max_image (fun j : G.neighborSet i ↦ s.localTime j)
    univ_nonempty
  refine ⟨j, ?_⟩
  unfold neighbourTime
  refine (sum_le_sum (fun k hk ↦ hj k hk)).trans ?_
  rw [sum_const, card_univ, G.card_neighborSet_eq_degree, nsmul_eq_mul]

variable {hG : ∀ v, (G.neighborSet v).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ} {c : ℝ}

local notation "S" => skeleton hG w ℓ ρ χ

theorem monotone_neighbourTime (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e k, 0 ≤ χ e k) (i : V) :
    Monotone fun n ↦ neighbourTime G i (S n) :=
  fun _ _ h ↦ sum_le_sum fun j _ ↦ monotone_skeleton_localTime hw hc hχ j h

theorem neighbourTime_pos (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e k, 0 ≤ χ e k) (hpos : ∀ v, 0 < ℓ v) (i : V) (n : ℕ) :
    0 < neighbourTime G i (S n) := by
  have := (hG i).to_subtype
  exact sum_pos (fun j _ ↦ (hpos j).trans_le
    ((admissible_skeleton hw hc hχ n).2 j)) univ_nonempty

/-- The local time at `i` and the sum at its neighbours cannot grow at the same step. -/
theorem neighbourTime_succ_eq_of_lt (i : V) (n : ℕ)
    (h : (S n).localTime i < (S (n + 1)).localTime i) :
    neighbourTime G i (S (n + 1)) = neighbourTime G i (S n) := by
  classical
  have he : i = (S n).pos := by
    by_contra hne
    rw [skeleton_succ_localTime, Function.update_of_ne hne] at h
    exact lt_irrefl _ h
  unfold neighbourTime
  refine sum_congr rfl fun j _ ↦ ?_
  have ha : G.Adj i j := j.2
  rw [skeleton_succ_localTime, Function.update_of_ne (he ▸ ha.ne')]

theorem outgoingRate_nonneg (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e k, 0 ≤ χ e k) (i : V) (n : ℕ) :
    0 ≤ outgoingRate i χ (S n) := by
  unfold outgoingRate
  refine sum_nonneg fun j _ ↦ ?_
  exact (sum_nonneg fun k _ ↦ hχ _ k).trans (skeleton_consumed_bounds hw hc hχ _ n).1

/-- The increase in the integrated outgoing rate, expressed as a sum over neighbours. -/
theorem outgoingRate_sub_eq_sum (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e k, 0 ≤ χ e k) (i : V) (n : ℕ) :
    outgoingRate i χ (S (n + 1)) - outgoingRate i χ (S n) =
      ∑ j : G.neighborSet i, w ((S n).localTime j) *
        ((S (n + 1)).localTime i - (S n).localTime i) := by
  rw [outgoingRate, outgoingRate, ← sum_sub_distrib, skeleton_succ]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [SkeletonState.consumed_step hG χ hw hc (admissible_skeleton hw hc hχ n),
    add_sub_cancel_left]
  rfl

private lemma outgoing_term_nonneg (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e k, 0 ≤ χ e k) (i : V) (n : ℕ) (j : G.neighborSet i) :
    0 ≤ w ((S n).localTime j) * ((S (n + 1)).localTime i - (S n).localTime i) :=
  mul_nonneg (hw _ ((hc j).trans ((admissible_skeleton hw hc hχ n).2 j))).le
    (sub_nonneg.mpr (monotone_skeleton_localTime hw hc hχ i (Nat.le_succ n)))

theorem monotone_outgoingRate (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e k, 0 ≤ χ e k) (i : V) :
    Monotone fun n ↦ outgoingRate i χ (S n) := by
  refine monotone_nat_of_le_succ fun n ↦ sub_nonneg.mp ?_
  rw [outgoingRate_sub_eq_sum hw hc hχ]
  exact sum_nonneg fun j _ ↦ outgoing_term_nonneg hw hc hχ i n j

theorem mul_localTime_sub_le_outgoingRate_sub (hw : ∀ t, c ≤ t → 0 < w t)
    (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e k, 0 ≤ χ e k) (i : V) (n : ℕ)
    (j : G.neighborSet i) :
    w ((S n).localTime j) * ((S (n + 1)).localTime i - (S n).localTime i) ≤
      outgoingRate i χ (S (n + 1)) - outgoingRate i χ (S n) := by
  rw [outgoingRate_sub_eq_sum hw hc hχ]
  exact single_le_sum (fun k _ ↦ outgoing_term_nonneg hw hc hχ i n k) (mem_univ j)

end NonlinearVRJP
