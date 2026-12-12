/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.Defs

/-!
# Basic API for the VRJP construction

Recursion equations, adjacency of consecutive positions, closed forms for jump times and
local times, non-negativity, monotonicity, conservation of total local time, and
consistency of the real-time local time at jump times.

The definitions themselves are in `NonlinearVRJP.Construction.Defs` (frozen).
-/

@[expose] public section

noncomputable section

open SimpleGraph Finset
open scoped ENNReal

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-! ### Basic API -/

section API

variable (hG : ∀ v, (G.neighborSet v).Nonempty) (w : ℝ → ℝ) (ℓ : V → ℝ) (ρ : V)
  (χ : G.Dart → ℕ → ℝ)

@[simp]
theorem skeleton_zero : skeleton hG w ℓ ρ χ 0 = SkeletonState.init ℓ ρ χ := rfl

theorem skeleton_succ (n : ℕ) :
    skeleton hG w ℓ ρ χ (n + 1) = (skeleton hG w ℓ ρ χ n).step hG w χ :=
  Function.iterate_succ_apply' _ _ _

@[simp] theorem skeleton_zero_time : (skeleton hG w ℓ ρ χ 0).time = 0 := rfl

@[simp] theorem skeleton_zero_pos : (skeleton hG w ℓ ρ χ 0).pos = ρ := rfl

@[simp] theorem skeleton_zero_localTime : (skeleton hG w ℓ ρ χ 0).localTime = ℓ := rfl

/-- The holding time at step `n`, `τ_{n+1} − τ_n`. -/
abbrev holding (n : ℕ) : ℝ := (skeleton hG w ℓ ρ χ n).holdingTime hG w

theorem skeleton_succ_time (n : ℕ) :
    (skeleton hG w ℓ ρ χ (n + 1)).time =
      (skeleton hG w ℓ ρ χ n).time + holding hG w ℓ ρ χ n := by
  rw [skeleton_succ]; rfl

theorem skeleton_succ_pos (n : ℕ) :
    (skeleton hG w ℓ ρ χ (n + 1)).pos = ((skeleton hG w ℓ ρ χ n).next hG w : V) := by
  rw [skeleton_succ]; rfl

open Classical in
theorem skeleton_succ_localTime (n : ℕ) :
    (skeleton hG w ℓ ρ χ (n + 1)).localTime =
      Function.update (skeleton hG w ℓ ρ χ n).localTime (skeleton hG w ℓ ρ χ n).pos
        ((skeleton hG w ℓ ρ χ n).localTime (skeleton hG w ℓ ρ χ n).pos +
          holding hG w ℓ ρ χ n) := by
  rw [skeleton_succ]; rfl

/-- Consecutive positions of the skeleton are neighbours. -/
theorem adj_skeleton_pos_succ (n : ℕ) :
    G.Adj (skeleton hG w ℓ ρ χ n).pos (skeleton hG w ℓ ρ χ (n + 1)).pos := by
  rw [skeleton_succ_pos]
  exact ((skeleton hG w ℓ ρ χ n).next hG w).2

/-- Consecutive positions of the skeleton are distinct. -/
theorem skeleton_pos_succ_ne (n : ℕ) :
    (skeleton hG w ℓ ρ χ (n + 1)).pos ≠ (skeleton hG w ℓ ρ χ n).pos :=
  (adj_skeleton_pos_succ hG w ℓ ρ χ n).ne'

/-- `τ_n = Σ_{k<n} (τ_{k+1} − τ_k)`. -/
theorem skeleton_time_eq_sum (n : ℕ) :
    (skeleton hG w ℓ ρ χ n).time = ∑ k ∈ range n, holding hG w ℓ ρ χ k := by
  induction n with
  | zero => simp [SkeletonState.init]
  | succ n ih => rw [skeleton_succ_time, ih, sum_range_succ]

open Classical in
/-- `L(v, τ_n) = ℓ_v + Σ_{k<n} 1{X_{τ_k} = v} (τ_{k+1} − τ_k)`. -/
theorem skeleton_localTime_eq_sum (n : ℕ) (v : V) :
    (skeleton hG w ℓ ρ χ n).localTime v =
      ℓ v + ∑ k ∈ range n,
        if (skeleton hG w ℓ ρ χ k).pos = v then holding hG w ℓ ρ χ k else 0 := by
  induction n with
  | zero => simp [SkeletonState.init]
  | succ n ih =>
    rw [skeleton_succ_localTime, sum_range_succ, ← add_assoc, ← ih]
    by_cases hv : (skeleton hG w ℓ ρ χ n).pos = v
    · rw [← hv, Function.update_self, ite_eq_left rfl]
    · rw [Function.update_of_ne (Ne.symm hv), ite_eq_right hv, add_zero]

/-- Conservation of total local time on a finite graph:
`Σ_v L(v, τ_n) = Σ_v ℓ_v + τ_n`. -/
theorem sum_skeleton_localTime [Fintype V] (n : ℕ) :
    ∑ v, (skeleton hG w ℓ ρ χ n).localTime v = ∑ v, ℓ v + (skeleton hG w ℓ ρ χ n).time := by
  classical
  simp_rw [skeleton_localTime_eq_sum, sum_add_distrib, skeleton_time_eq_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_ite_eq]
  simp

end API

/-! ### Non-negativity of residuals and holding times -/

section Nonneg

variable {hG : ∀ v, (G.neighborSet v).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ} {ρ : V}
  {χ : G.Dart → ℕ → ℝ} {c : ℝ}

/-- Invariant of the recursion: residuals are non-negative and local times dominate `ℓ`. -/
def Admissible (ℓ : V → ℝ) (s : SkeletonState G) : Prop :=
  (∀ e, 0 ≤ s.residual e) ∧ ∀ v, ℓ v ≤ s.localTime v

theorem SkeletonState.holdingTime_nonneg (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
    {s : SkeletonState G} (hs : Admissible ℓ s) : 0 ≤ s.holdingTime hG w :=
  div_nonneg (hs.1 _) (hw _ ((hc _).trans (hs.2 _))).le

theorem SkeletonState.admissible_step (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e k, 0 ≤ χ e k) {s : SkeletonState G} (hs : Admissible ℓ s) :
    Admissible ℓ (s.step hG w χ) := by
  classical
  have hΔ := s.holdingTime_nonneg (hG := hG) hw hc hs
  refine ⟨fun e ↦ ?_, fun v ↦ ?_⟩
  · simp only [step]
    split_ifs with h1 h2
    · exact hχ _ _
    · -- `𝔢(i,j) − w(L(j)) Δ ≥ 0` because `Δ ≤ 𝔢(i,j)/w(L(j))`
      have hadj : e.snd ∈ G.neighborSet s.pos := by
        rw [← h1]; exact e.adj
      have hwpos : 0 < w (s.localTime e.snd) := hw _ ((hc _).trans (hs.2 _))
      have hmin := s.ratio_next_le hG w ⟨e.snd, hadj⟩
      have hdart : (⟨(s.pos, e.snd), hadj⟩ : G.Dart) = e := by
        ext
        · exact h1.symm
        · rfl
      simp only [ratio, hdart] at hmin
      have : w (s.localTime e.snd) * s.holdingTime hG w ≤ s.residual e := by
        rw [holdingTime]
        calc w (s.localTime e.snd) * s.ratio w (s.next hG w)
            ≤ w (s.localTime e.snd) * (s.residual e / w (s.localTime e.snd)) :=
              mul_le_mul_of_nonneg_left hmin hwpos.le
          _ = s.residual e := by field_simp
      linarith
    · exact hs.1 e
  · simp only [step]
    by_cases hv : v = s.pos
    · rw [hv, Function.update_self]; linarith [hs.2 s.pos]
    · rw [Function.update_of_ne hv]; exact hs.2 v

theorem admissible_skeleton (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e k, 0 ≤ χ e k) (n : ℕ) : Admissible ℓ (skeleton hG w ℓ ρ χ n) := by
  induction n with
  | zero => exact ⟨fun e ↦ hχ e 0, fun v ↦ le_rfl⟩
  | succ n ih =>
    rw [skeleton_succ]
    exact SkeletonState.admissible_step hw hc hχ ih

theorem holding_nonneg (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e k, 0 ≤ χ e k) (n : ℕ) : 0 ≤ holding hG w ℓ ρ χ n :=
  SkeletonState.holdingTime_nonneg hw hc (admissible_skeleton hw hc hχ n)

/-- Jump times are non-decreasing. -/
theorem monotone_skeleton_time (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e k, 0 ≤ χ e k) : Monotone fun n ↦ (skeleton hG w ℓ ρ χ n).time := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [skeleton_succ_time]
  linarith [holding_nonneg (hG := hG) (ρ := ρ) hw hc hχ n]

/-- Local times at jump times are non-decreasing. -/
theorem monotone_skeleton_localTime (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e k, 0 ≤ χ e k) (v : V) :
    Monotone fun n ↦ (skeleton hG w ℓ ρ χ n).localTime v := by
  classical
  refine monotone_nat_of_le_succ fun n ↦ ?_
  simp only [skeleton_localTime_eq_sum, sum_range_succ]
  split_ifs
  · linarith [holding_nonneg (hG := hG) (ρ := ρ) hw hc hχ n]
  · linarith

/-- Consistency of the two descriptions of local time (deviation D4): the real-time local
time `L(v, t)` evaluated at a jump time `t = τ_n` equals the skeleton's `L(v, τ_n)`. -/
theorem localTime_skeleton_time (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e k, 0 ≤ χ e k) (n : ℕ) (v : V) :
    localTime hG w ℓ ρ χ v (skeleton hG w ℓ ρ χ n).time =
      (skeleton hG w ℓ ρ χ n).localTime v := by
  classical
  have hmono := monotone_skeleton_time (hG := hG) (ρ := ρ) hw hc hχ
  rw [skeleton_localTime_eq_sum, localTime]
  congr 1
  rw [tsum_eq_sum (s := range n)]
  · refine sum_congr rfl fun k hk ↦ ?_
    have hk' : k + 1 ≤ n := mem_range.mp hk
    have h1 : (skeleton hG w ℓ ρ χ (k + 1)).time ≤ (skeleton hG w ℓ ρ χ n).time := hmono hk'
    have h2 : (skeleton hG w ℓ ρ χ k).time ≤ (skeleton hG w ℓ ρ χ n).time :=
      hmono (Nat.le_of_succ_le hk')
    split_ifs
    · rw [min_eq_left h1, min_eq_left h2, skeleton_succ_time]; ring
    · rfl
  · intro k hk
    have hk' : n ≤ k := by simpa using hk
    have h1 : (skeleton hG w ℓ ρ χ n).time ≤ (skeleton hG w ℓ ρ χ (k + 1)).time :=
      hmono (hk'.trans (Nat.le_succ k))
    have h2 : (skeleton hG w ℓ ρ χ n).time ≤ (skeleton hG w ℓ ρ χ k).time := hmono hk'
    split_ifs
    · rw [min_eq_right h1, min_eq_right h2, sub_self]
    · rfl

end Nonneg

end NonlinearVRJP
