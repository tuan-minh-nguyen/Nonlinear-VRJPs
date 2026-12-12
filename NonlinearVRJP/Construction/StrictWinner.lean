/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.EnlargeClock

/-!
# The next vertex and the holding time

For Proposition 2.1 (`paper/main.tex`, lines 253–265 and 271–306), we
identify the event specifying both the destination and the holding time
with a strict minimum of the residual clocks divided by the rates.
-/

public section

open SimpleGraph

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty}
  {w : ℝ → ℝ} {ℓ : V → ℝ} {ρ : V} {χ : G.Dart → ℕ → ℝ} {c : ℝ}

local notation "S" => skeleton hG w ℓ ρ χ

/-- A second minimiser would have zero residual immediately after the jump. -/
theorem skeleton_step_iff_strict_min (hw : ∀ t, c ≤ t → 0 < w t)
    (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e k, 0 ≤ χ e k)
    (hstrict : ∀ n e, 0 < (S n).residual e)
    (n : ℕ) (v : V) (j : G.neighborSet v) (hp : (S n).pos = v) (B : Set ℝ) :
    ((S (n+1)).pos = j.val ∧ (S (n+1)).time - (S n).time ∈ B) ↔
      ((S n).residual ⟨(v,j),j.property⟩ / w ((S n).localTime j) ∈ B ∧
        ∀ i : G.neighborSet v, i ≠ j →
          (S n).residual ⟨(v,j),j.property⟩ / w ((S n).localTime j) <
          (S n).residual ⟨(v,i),i.property⟩ / w ((S n).localTime i)) := by
  subst v
  have hr (u : V) : 0 < w ((S n).localTime u) :=
    hw _ ((hc u).trans ((admissible_skeleton hw hc hχ n).2 u))
  let d := fun u : G.neighborSet (S n).pos ↦ (⟨((S n).pos,u.val),u.property⟩ : G.Dart)
  have he (h : ((S n).next hG w).val = j.val) :
      (S n).residual (d j) / w ((S n).localTime j) = holding hG w ℓ ρ χ n :=
    (div_eq_iff (hr j).ne').mpr ((edge_time_eq (hG := hG) hr (d j) rfl h.symm).symm.trans
      (mul_comm _ _))
  rw [skeleton_succ_pos, skeleton_succ_time, add_sub_cancel_left]
  constructor
  · rintro ⟨h, hB⟩
    rw [he h]
    refine ⟨hB, fun i hij ↦ ?_⟩
    have hne : (d i).snd ≠ ((S n).next hG w).val :=
      fun h' ↦ hij (Subtype.ext (h'.trans h))
    have hs := hstrict (n+1) (d i)
    rw [skeleton_succ] at hs
    simp only [SkeletonState.step, ite_eq_left (show (d i).fst = (S n).pos from rfl),
      ite_eq_right hne] at hs
    exact (lt_div_iff₀' (hr i)).mpr (sub_pos.mp hs)
  · rintro ⟨hB, hmin⟩
    have h : ((S n).next hG w).val = j.val := by
      by_contra hne
      have hle := (le_div_iff₀' (hr j)).mpr (edge_time_le (hG := hG) hr (d j) rfl)
      exact (not_lt_of_ge hle) (hmin ((S n).next hG w)
        (fun heq ↦ hne (congrArg Subtype.val heq)))
    exact ⟨h, (he h) ▸ hB⟩

end NonlinearVRJP
