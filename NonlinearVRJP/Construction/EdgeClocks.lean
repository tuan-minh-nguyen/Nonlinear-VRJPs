/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.Skeleton

/-!
# Clocks on directed edges

We follow the recursion in `paper/main.tex`, lines 225–266. For a directed edge
`e = (i,j)` we compare the sum of the clocks used so far with the increase of
the local time at `i`. Each increment is weighted by the current rate at `j`.
-/

@[expose] public section

noncomputable section

open SimpleGraph Finset
open scoped ENNReal

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V}

/-- Cumulative rate integrated along an edge, including the part of the current
clock already used. The initial clock has index zero. -/
def SkeletonState.consumed (s : SkeletonState G) (χ : G.Dart → ℕ → ℝ) (e : G.Dart) : ℝ :=
  (∑ k ∈ range (s.jumps e + 1), χ e k) - s.residual e

variable [G.LocallyFinite] {hG : ∀ v, (G.neighborSet v).Nonempty}
  {w : ℝ → ℝ} {ℓ : V → ℝ} {ρ : V} {χ : G.Dart → ℕ → ℝ} {c : ℝ}

theorem SkeletonState.consumed_step (hG : ∀ v, (G.neighborSet v).Nonempty)
    (χ : G.Dart → ℕ → ℝ) (hw : ∀ t, c ≤ t → 0 < w t)
    (hc : ∀ v, c ≤ ℓ v) {s : SkeletonState G} (hs : Admissible ℓ s) (e : G.Dart) :
    (s.step hG w χ).consumed χ e = s.consumed χ e +
      w (s.localTime e.snd) * ((s.step hG w χ).localTime e.fst - s.localTime e.fst) := by
  classical
  by_cases hi : e.fst = s.pos
  · by_cases hj : e.snd = (s.next hG w : V)
    · have he : (⟨(s.pos, s.next hG w), (s.next hG w).2⟩ : G.Dart) = e := by
        ext
        · exact hi.symm
        · exact hj.symm
      have ht : w (s.localTime e.snd) * s.holdingTime hG w = s.residual e := by
        have hpos := hw _ ((hc e.snd).trans (hs.2 _))
        unfold holdingTime ratio
        rw [he, ← hj, mul_div_cancel₀ _ hpos.ne']
      simp only [consumed, step, ite_eq_left hi, ite_eq_left hj, ite_eq_left (And.intro hi hj)]
      simp only [hi, Function.update_self, add_sub_cancel_left, ht, sum_range_succ]
      ring
    · simp only [consumed, step, ite_eq_left hi, ite_eq_right hj, ite_eq_right (not_and_of_not_right _ hj)]
      simp only [hi, Function.update_self, add_sub_cancel_left]
      ring
  · simp only [consumed, step, ite_eq_right hi, ite_eq_right (not_and_of_not_left _ hi),
      Function.update_of_ne hi, sub_self, mul_zero, add_zero]

theorem skeleton_residual_le_clock (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e k, 0 ≤ χ e k) (e : G.Dart) (n : ℕ) :
    (skeleton hG w ℓ ρ χ n).residual e ≤ χ e ((skeleton hG w ℓ ρ χ n).jumps e) := by
  classical
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have hs := admissible_skeleton (hG := hG) (ρ := ρ) hw hc hχ n
    have hp := hw _ ((hc e.snd).trans (hs.2 _))
    have ht := SkeletonState.holdingTime_nonneg (hG := hG) hw hc hs
    rw [skeleton_succ]
    simp only [SkeletonState.step]
    split_ifs with hi hj h
    all_goals first | exact le_rfl | exact ih |
      exact (sub_le_self _ (mul_nonneg hp.le ht)).trans ih | grind

/-- At every jump the integrated rate is between two successive clock sums. -/
theorem skeleton_consumed_bounds (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e k, 0 ≤ χ e k) (e : G.Dart) (n : ℕ) :
    let s := skeleton hG w ℓ ρ χ n
    (∑ k ∈ range (s.jumps e), χ e k) ≤ s.consumed χ e ∧
      s.consumed χ e ≤ ∑ k ∈ range (s.jumps e + 1), χ e k := by
  dsimp only [SkeletonState.consumed]
  constructor
  · rw [sum_range_succ, le_sub_iff_add_le]
    exact add_le_add le_rfl (skeleton_residual_le_clock hw hc hχ e n)
  · exact sub_le_self _ ((admissible_skeleton hw hc hχ n).1 _)

/-- Comparison with the local time at the tail of the edge for a monotone rate. -/
theorem skeleton_consumed_comparison (hw : ∀ t, c ≤ t → 0 < w t)
    (hm : MonotoneOn w (Set.Ici c)) (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e k, 0 ≤ χ e k)
    (e : G.Dart) (n : ℕ) :
    let s := skeleton hG w ℓ ρ χ n
    w c * (s.localTime e.fst - ℓ e.fst) ≤ s.consumed χ e ∧
      s.consumed χ e ≤ w (s.localTime e.snd) * (s.localTime e.fst - ℓ e.fst) := by
  induction n with
  | zero => simp [SkeletonState.consumed, SkeletonState.init]
  | succ n ih =>
    let s := skeleton hG w ℓ ρ χ n
    let t := skeleton hG w ℓ ρ χ (n + 1)
    have hs : Admissible ℓ s := admissible_skeleton hw hc hχ n
    have hij : ∀ v, s.localTime v ≤ t.localTime v := fun v ↦
      monotone_skeleton_localTime hw hc hχ v (Nat.le_succ n)
    have hj : c ≤ s.localTime e.snd := (hc _).trans (hs.2 _)
    have he : t.consumed χ e = s.consumed χ e +
        w (s.localTime e.snd) * (t.localTime e.fst - s.localTime e.fst) := by
      dsimp only [t]
      rw [skeleton_succ]
      exact SkeletonState.consumed_step hG χ hw hc hs e
    dsimp only
    rw [he, show t.localTime e.fst - ℓ e.fst =
      (s.localTime e.fst - ℓ e.fst) + (t.localTime e.fst - s.localTime e.fst) by ring,
      mul_add]
    constructor
    · exact add_le_add ih.1 (mul_le_mul_of_nonneg_right (hm le_rfl hj hj)
        (sub_nonneg.mpr (hij _)))
    · refine (add_le_add_left ih.2 _).trans ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_right (hm hj (hj.trans (hij _)) (hij _))
        (add_nonneg (sub_nonneg.mpr (hs.2 _)) (sub_nonneg.mpr (hij _)))

/-- Finiteness of total local time is equivalent to boundedness at jump times. -/
theorem totalLocalTime_ne_top_iff (v : V) :
    totalLocalTime hG w ℓ ρ χ v ≠ ⊤ ↔
      BddAbove (Set.range fun n ↦ (skeleton hG w ℓ ρ χ n).localTime v) := by
  constructor
  · intro h
    refine ⟨(totalLocalTime hG w ℓ ρ χ v).toReal, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (ENNReal.ofReal_le_iff_le_toReal h).mp (le_iSup
      (fun k ↦ ENNReal.ofReal ((skeleton hG w ℓ ρ χ k).localTime v)) n)
  · rintro ⟨B, hB⟩
    exact ((iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
      (hB (Set.mem_range_self n))).trans_lt ENNReal.ofReal_lt_top).ne

theorem monotone_skeleton_jumps (e : G.Dart) :
    Monotone fun n ↦ (skeleton hG w ℓ ρ χ n).jumps e := by
  classical
  apply monotone_nat_of_le_succ
  intro n
  rw [skeleton_succ]
  simp only [SkeletonState.step]
  split <;> omega

open Classical in
theorem skeleton_jumps_succ (e : G.Dart) (n : ℕ) :
    (skeleton hG w ℓ ρ χ (n + 1)).jumps e =
      if e.fst = (skeleton hG w ℓ ρ χ n).pos ∧
        e.snd = (skeleton hG w ℓ ρ χ (n + 1)).pos then
        (skeleton hG w ℓ ρ χ n).jumps e + 1 else (skeleton hG w ℓ ρ χ n).jumps e := by
  rw [skeleton_succ]
  rfl

/-- An edge is crossed finitely often precisely when its crossing counts are bounded. -/
theorem finite_crossings_iff (e : G.Dart) :
    {n | e.fst = (skeleton hG w ℓ ρ χ n).pos ∧
      e.snd = (skeleton hG w ℓ ρ χ (n + 1)).pos}.Finite ↔
    BddAbove (Set.range fun n ↦ (skeleton hG w ℓ ρ χ n).jumps e) := by
  classical
  constructor
  · intro hf
    obtain ⟨N, hN⟩ := hf.bddAbove
    refine ⟨(skeleton hG w ℓ ρ χ (N + 1)).jumps e, ?_⟩
    rintro _ ⟨n, rfl⟩
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      by_cases h : n ≤ N
      · exact monotone_skeleton_jumps e (Nat.succ_le_succ h)
      · dsimp only
        rw [skeleton_jumps_succ e n]
        split
        · rename_i hx
          exact (h (hN hx)).elim
        · exact ih
  · rintro ⟨B, hB⟩
    by_contra hinf
    have hub (k : ℕ) : ∃ n, k ≤ (skeleton hG w ℓ ρ χ n).jumps e := by
      induction k with
      | zero => exact ⟨0, le_rfl⟩
      | succ k ih =>
        obtain ⟨n, hn⟩ := ih
        obtain ⟨m, hm, hnm⟩ := Set.infinite_iff_exists_gt.mp hinf n
        refine ⟨m + 1, ?_⟩
        simp only [Set.mem_ofPred_eq] at hm
        rw [skeleton_jumps_succ, ite_eq_left hm]
        exact Nat.succ_le_succ (hn.trans (monotone_skeleton_jumps e hnm.le))
    obtain ⟨n, hn⟩ := hub (B + 1)
    exact Nat.not_succ_le_self B (hn.trans (hB (Set.mem_range_self n)))

omit [G.LocallyFinite] in
private theorem clockSum_mono (hχ : ∀ e k, 0 ≤ χ e k) (e : G.Dart) :
    Monotone fun n ↦ ∑ k ∈ range n, χ e k :=
  fun _ _ h ↦ sum_le_sum_of_subset_of_nonneg (range_mono h) (fun k _ _ ↦ hχ e k)

/-- If an outgoing edge is crossed only finitely often, its tail has finite local time. -/
theorem totalLocalTime_ne_top_of_bddAbove_jumps (hw : ∀ t, c ≤ t → 0 < w t)
    (hm : MonotoneOn w (Set.Ici c)) (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e k, 0 ≤ χ e k)
    (e : G.Dart) (hb : BddAbove (Set.range fun n ↦ (skeleton hG w ℓ ρ χ n).jumps e)) :
    totalLocalTime hG w ℓ ρ χ e.fst ≠ ⊤ := by
  obtain ⟨M, hM⟩ := hb
  refine (totalLocalTime_ne_top_iff _).mpr ⟨(∑ k ∈ range (M + 1), χ e k) / w c + ℓ e.fst, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [← sub_le_iff_le_add, le_div_iff₀ (hw _ le_rfl), mul_comm]
  exact (skeleton_consumed_comparison hw hm hc hχ e n).1.trans
    ((skeleton_consumed_bounds hw hc hχ e n).2.trans
      (clockSum_mono hχ e (Nat.succ_le_succ (hM (Set.mem_range_self n)))))

/-- If the two local times are finite, the walk crosses this edge only finitely often. -/
theorem bddAbove_jumps_of_totalLocalTime_ne_top (hw : ∀ t, c ≤ t → 0 < w t)
    (hm : MonotoneOn w (Set.Ici c)) (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e k, 0 ≤ χ e k)
    (e : G.Dart) (hdiv : ¬ BddAbove (Set.range fun n ↦ ∑ k ∈ range n, χ e k))
    (hi : totalLocalTime hG w ℓ ρ χ e.fst ≠ ⊤) (hj : totalLocalTime hG w ℓ ρ χ e.snd ≠ ⊤) :
    BddAbove (Set.range fun n ↦ (skeleton hG w ℓ ρ χ n).jumps e) := by
  obtain ⟨A, hA⟩ := (totalLocalTime_ne_top_iff _).mp hi
  obtain ⟨B, hB⟩ := (totalLocalTime_ne_top_iff _).mp hj
  by_contra h
  refine hdiv ⟨w B * (A - ℓ e.fst), ?_⟩
  rintro _ ⟨k, rfl⟩
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := not_bddAbove_iff.mp h k
  have hs := admissible_skeleton (hG := hG) (ρ := ρ) hw hc hχ n
  have hl := (hc e.snd).trans (hs.2 _)
  have hu := hB (Set.mem_range_self n)
  refine (clockSum_mono hχ e hn.le).trans ((skeleton_consumed_bounds hw hc hχ e n).1.trans
    ((skeleton_consumed_comparison hw hm hc hχ e n).2.trans ?_))
  exact mul_le_mul (hm hl (hl.trans hu) hu) (sub_le_sub (hA (Set.mem_range_self n)) le_rfl)
    (sub_nonneg.mpr (hs.2 _)) (hw _ (hl.trans hu)).le

end NonlinearVRJP
