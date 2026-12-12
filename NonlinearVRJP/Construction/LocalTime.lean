/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.Skeleton
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Local times between jumps

Source: `paper/main.tex`, lines 99–106, 225–266 and 2202–2203.

We bound the time spent at one vertex in any interval by the length of the interval.
The truncated sums telescope, so we do not need a non-explosion assumption here.
-/

public section

noncomputable section

open SimpleGraph Set

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ} {ρ : V}
  {χ : G.Dart → ℕ → ℝ} {c : ℝ}

private theorem sum_le_of_le_increments {d f : ℕ → ℝ} (h : ∀ k, f k ≤ d (k + 1) - d k)
    (n : ℕ) : ∑ k ∈ Finset.range n, f k ≤ d n - d 0 := by
  rw [← Finset.sum_range_sub]
  exact Finset.sum_le_sum fun k _ ↦ h k

/-- The time spent at vertex `v` between `s` and `t` belongs to `[0, t - s]`. -/
theorem localTime_sub_mem_Icc (hw : ∀ r, c ≤ r → 0 < w r) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e k, 0 ≤ χ e k) (v : V) {s t : ℝ} (hst : s ≤ t) :
    localTime hG w ℓ ρ χ v t - localTime hG w ℓ ρ χ v s ∈ Icc 0 (t - s) := by
  classical
  let τ : ℕ → ℝ := fun k ↦ (skeleton hG w ℓ ρ χ k).time
  let f (r : ℝ) (k : ℕ) :=
    if (skeleton hG w ℓ ρ χ k).pos = v then min (τ (k + 1)) r - min (τ k) r else 0
  have hτ : Monotone τ := monotone_skeleton_time hw hc hχ
  have hsum (r : ℝ) : Summable (f r) := by
    have hmin (k : ℕ) : 0 ≤ min (τ (k + 1)) r - min (τ k) r :=
      sub_nonneg.mpr (min_le_min_right _ (hτ (Nat.le_succ k)))
    apply summable_of_sum_range_le (c := r - min (τ 0) r)
    · intro k
      unfold f
      split
      · exact hmin k
      · exact le_rfl
    intro n
    refine (sum_le_of_le_increments (d := fun k ↦ min (τ k) r) ?_ n).trans
      (sub_le_sub (min_le_right _ _) le_rfl)
    · intro k
      unfold f
      split
      · exact le_rfl
      · exact hmin k
  let d (k : ℕ) := min (τ k) t - min (τ k) s
  have hmono (k : ℕ) : 0 ≤ d (k + 1) - d k := by
    have h := hτ (Nat.le_succ k)
    unfold d
    simp only [min_def]
    split_ifs <;> linarith
  have hdiff (k : ℕ) : f t k - f s k ∈ Icc 0 (d (k + 1) - d k) := by
    unfold f
    split
    · have e : min (τ (k + 1)) t - min (τ k) t - (min (τ (k + 1)) s - min (τ k) s) =
          d (k + 1) - d k := by unfold d; ring
      rw [e]
      exact ⟨hmono k, le_rfl⟩
    · rw [sub_self]
      exact ⟨le_rfl, hmono k⟩
  change ℓ v + ∑' k, f t k - (ℓ v + ∑' k, f s k) ∈ Icc 0 (t - s)
  rw [add_sub_add_left_eq_sub, ← (hsum t).tsum_sub (hsum s)]
  refine ⟨tsum_nonneg (fun k ↦ (hdiff k).1),
    Real.tsum_le_of_sum_range_le (fun k ↦ (hdiff k).1) fun n ↦ ?_⟩
  refine (sum_le_of_le_increments (d := d) (fun k ↦ (hdiff k).2) n).trans ?_
  have hd0 : 0 ≤ d 0 := sub_nonneg.mpr (min_le_min_left _ hst)
  refine (sub_le_self _ hd0).trans ?_
  unfold d
  simp only [min_def]
  split_ifs <;> linarith

/-- Each local time is a 1-Lipschitz function of time. -/
theorem lipschitzWith_localTime (hw : ∀ r, c ≤ r → 0 < w r) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e k, 0 ≤ χ e k) (v : V) :
    LipschitzWith 1 (localTime hG w ℓ ρ χ v) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  simp only [NNReal.coe_one, one_mul]
  wlog h : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s t]
    exact this _ _ (le_of_not_ge h)
  have hst := localTime_sub_mem_Icc (hG := hG) (ρ := ρ) hw hc hχ v h
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_sub_comm s t,
    abs_of_nonneg hst.1, abs_of_nonneg (sub_nonneg.mpr h)]
  exact hst.2

/-- Local times at time `t ≥ 0` lie between `ℓ v` and `ℓ v + t`. -/
theorem localTime_mem_Icc (hw : ∀ r, c ≤ r → 0 < w r) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e k, 0 ≤ χ e k) (v : V) {t : ℝ} (ht : 0 ≤ t) :
    localTime hG w ℓ ρ χ v t ∈ Icc (ℓ v) (ℓ v + t) := by
  have h := localTime_sub_mem_Icc (hG := hG) (ρ := ρ) hw hc hχ v ht
  have hzero : localTime hG w ℓ ρ χ v 0 = ℓ v :=
    localTime_skeleton_time hw hc hχ 0 v
  rw [hzero, sub_zero] at h
  exact ⟨sub_nonneg.mp h.1, sub_le_iff_le_add'.mp h.2⟩

end NonlinearVRJP
