/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.ShiftPath

/-!
# Translating the current residual

For Proposition 2.1 (`paper/main.tex`, lines 275–298), we fix a directed
edge e and the number m of its traversals. On that event the condition
that the residual exceeds a is equivalent to subtracting a from clock m
on edge e while preserving the jump history and the other residuals.
-/

public section

open SimpleGraph Set

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ} {ρ : V}
  {χ ψ : G.Dart → ℕ → ℝ} {c : ℝ}

local notation "S" => skeleton hG w ℓ ρ χ
local notation "U" => skeleton hG w ℓ ρ ψ

/-- At a fixed traversal count, we translate a survival event to an event
on the modified array. The count itself and all recorded times are unchanged. -/
theorem residual_shift_iff [DecidableEq G.Dart] (hw : ∀ t, c ≤ t → 0 < w t)
    (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ d j, 0 ≤ χ d j)
    (hstrict : ∀ k d, 0 < (S k).residual d) (e : G.Dart) (m n : ℕ)
    {a : G.Dart → ℝ} (ha : 0 ≤ a e) (he : ψ e m = χ e m - a e)
    (hoff : ∀ d j, (d,j) ≠ (e,m) → ψ d j = χ d j)
    (hstrict' : a e < χ e m → ∀ k d, 0 < (U k).residual d)
    {I : Finset G.Dart} (heI : e ∉ I)
    (A : Set (Fin (n + 1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ))) :
    ((S n).jumps e = m ∧ jumpHistory hG w ℓ ρ χ n ∈ A ∧
      ∀ d ∈ insert e I, a d < (S n).residual d) ↔
    (a e < χ e m ∧ (U n).jumps e = m ∧ jumpHistory hG w ℓ ρ ψ n ∈ A ∧
      ∀ d ∈ I, a d < (U n).residual d) := by
  have hne (d : G.Dart) (hd : d ∈ I) : d ≠ e := fun h ↦ heI (h ▸ hd)
  rw [Finset.forall_mem_insert]
  constructor
  · rintro ⟨hj, hH, hR, hI⟩
    have hpos : 0 < (S n).residual e + (ψ e m - χ e m) := by rw [he]; linarith
    obtain ⟨hH', hj', _, hd⟩ :=
      jumpHistory_eq_of_active_clock hw hc hχ e m n hoff hstrict hj hpos
    have hh := skeleton_residual_le_clock (hG := hG) (ρ := ρ) hw hc hχ e n
    rw [hj] at hh
    rw [hH', hj']
    exact ⟨hR.trans_le hh, hj, hH, fun d h ↦ by rw [hd d (hne d h)]; exact hI d h⟩
  · rintro ⟨hlt, hj, hH, hI⟩
    have hp (d : G.Dart) (j : ℕ) : 0 ≤ ψ d j := by
      by_cases h : (d,j) = (e,m)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rw [he]
        exact sub_nonneg.mpr hlt.le
      · rw [hoff d j h]
        exact hχ d j
    have hpos : 0 < (U n).residual e + (χ e m - ψ e m) := by
      rw [he, sub_sub_cancel]
      exact add_pos_of_pos_of_nonneg (hstrict' hlt n e) ha
    obtain ⟨hH', hj', hr, hd⟩ := jumpHistory_eq_of_active_clock (ψ := χ) hw hc hp e m n
      (fun d j h ↦ (hoff d j h).symm) (hstrict' hlt) hj hpos
    rw [hH', hj', hr, he, sub_sub_cancel]
    exact ⟨hj, hH, lt_add_of_pos_left _ (hstrict' hlt n e),
      fun d h ↦ by rw [hd d (hne d h)]; exact hI d h⟩

end NonlinearVRJP
