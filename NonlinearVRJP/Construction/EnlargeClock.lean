/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.EdgeClocks

/-!
# Increasing one clock before the first tie

In Proposition 2.1 (`paper/main.tex`, lines 271–310), the first occurrence
of a zero residual corresponds to a tie for the minimum. We increase the
clock responsible for such a residual, keeping the other clocks fixed.
The holding times up to the tie remain unchanged. At the tie we do not
require the two constructions to choose the same neighbour.
-/

public section

open SimpleGraph

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty}
  {w : ℝ → ℝ} {ℓ : V → ℝ} {ρ : V} {χ χ' : G.Dart → ℕ → ℝ} {c : ℝ}

theorem edge_time_le {s : SkeletonState G} (hw : ∀ v, 0 < w (s.localTime v))
    (d : G.Dart) (hd : d.fst = s.pos) :
    w (s.localTime d.snd) * s.holdingTime hG w ≤ s.residual d := by
  let j : G.neighborSet s.pos := ⟨d.snd, by rw [← hd]; exact d.adj⟩
  have he : (⟨(s.pos, j), j.2⟩ : G.Dart) = d := Dart.toProd_injective (Prod.ext hd.symm rfl)
  rw [mul_comm]
  refine (le_div_iff₀ (hw _)).mp ?_
  have h := s.ratio_next_le hG w j
  unfold SkeletonState.ratio at h
  rw [he] at h
  exact h

theorem edge_time_eq {s : SkeletonState G} (hw : ∀ v, 0 < w (s.localTime v))
    (d : G.Dart) (hd : d.fst = s.pos) (hj : d.snd = (s.next hG w : V)) :
    w (s.localTime d.snd) * s.holdingTime hG w = s.residual d := by
  have he : (⟨(s.pos, s.next hG w), (s.next hG w).2⟩ : G.Dart) = d :=
    Dart.toProd_injective (Prod.ext hd.symm hj.symm)
  unfold SkeletonState.holdingTime SkeletonState.ratio
  rw [he, ← hj, mul_div_cancel₀ _ (hw _).ne']

private theorem earlier_next {s u : SkeletonState G}
    (hp : u.pos = s.pos) (hl : u.localTime = s.localTime)
    (hw : ∀ v, 0 < w (s.localTime v))
    (hr : ∀ d, s.residual d ≤ u.residual d)
    (ht : u.holdingTime hG w = s.holdingTime hG w)
    (hs : ∀ d, 0 < (s.step hG w χ).residual d) :
    (u.next hG w : V) = (s.next hG w : V) := by
  classical
  let d : G.Dart := ⟨(u.pos, u.next hG w), (u.next hG w).2⟩
  have hdu : d.fst = u.pos := rfl
  have hd : d.fst = s.pos := hp
  have he := edge_time_eq (s := u) (hG := hG) (by rw [hl]; exact hw) d hdu rfl
  rw [hl, ht] at he
  by_contra hne
  have hs' := hs d
  simp only [SkeletonState.step, ite_eq_left hd,
    ite_eq_right (show d.snd ≠ (s.next hG w : V) from hne), he] at hs'
  exact (not_lt_of_ge (hr d)) (sub_pos.mp hs')

variable (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ d i, 0 < χ d i)
  (e : G.Dart) (m n : ℕ) (hgt : χ e m < χ' e m)
  (hoff : ∀ d k, (d,k) ≠ (e,m) → χ' d k = χ d k)

local notation "S" => skeleton hG w ℓ ρ χ
local notation "U" => skeleton hG w ℓ ρ χ'

private def agreeBefore (χ χ' : G.Dart → ℕ → ℝ) (s u : SkeletonState G) : Prop :=
  u.pos = s.pos ∧ u.localTime = s.localTime ∧ u.jumps = s.jumps ∧
  ∀ d, u.residual d = s.residual d + (χ' d (s.jumps d) - χ d (s.jumps d))

include hw hc hχ hgt hoff

private theorem holding_eq_enlarge (hjm : (S n).jumps e = m) {k : ℕ} (hk : k < n)
    (ha : agreeBefore χ χ' (S k) (U k)) :
    (U k).holdingTime hG w = (S k).holdingTime hG w ∧
      ∀ d, (S k).residual d ≤ (U k).residual d := by
  classical
  obtain ⟨hp, hl, _, he⟩ := ha
  have hs := admissible_skeleton (hG := hG) (ρ := ρ) hw hc (fun d i ↦ (hχ d i).le) k
  have hw' (v : V) : 0 < w ((S k).localTime v) := hw _ ((hc v).trans (hs.2 v))
  have hu' (v : V) : 0 < w ((U k).localTime v) := by rw [hl]; exact hw' _
  have hr (d : G.Dart) : (S k).residual d ≤ (U k).residual d := by
    rw [he]
    apply le_add_of_nonneg_right
    by_cases hd : (d, (S k).jumps d) = (e,m)
    · obtain ⟨hd', hm⟩ := Prod.mk.inj hd
      rw [hm, hd']
      exact sub_nonneg.mpr hgt.le
    · rw [hoff _ _ hd, sub_self]
  refine ⟨le_antisymm ?_ ?_, hr⟩
  · let d : G.Dart := ⟨((S k).pos, (S k).next hG w), ((S k).next hG w).2⟩
    have heq : (d, (S k).jumps d) ≠ (e, m) := by
      intro h
      obtain ⟨hd, hm⟩ := Prod.mk.inj h
      have hle : (S (k+1)).jumps d ≤ m := by
        rw [hd, ← hjm]
        exact monotone_skeleton_jumps _ hk
      rw [skeleton_jumps_succ, ite_eq_left ⟨rfl, by rw [skeleton_succ_pos]⟩, hm] at hle
      exact Nat.not_succ_le_self _ hle
    have hu := edge_time_le (hG := hG) hu' d hp.symm
    rw [hl, he, hoff _ _ heq, sub_self, add_zero, ← edge_time_eq (hG := hG) hw' d rfl rfl] at hu
    exact le_of_mul_le_mul_left hu (hw' _)
  · let d : G.Dart := ⟨((U k).pos, (U k).next hG w), ((U k).next hG w).2⟩
    have hv := (edge_time_le (hG := hG) hw' d hp).trans (hr d)
    rw [← edge_time_eq (hG := hG) hu' d rfl rfl, hl] at hv
    exact le_of_mul_le_mul_left hv (hw' _)

private theorem agree_enlarge (hstrict : ∀ k < n, ∀ d, 0 < (S k).residual d)
    (hjm : (S n).jumps e = m) {k : ℕ} (hk : k < n) :
    agreeBefore χ χ' (S k) (U k) := by
  classical
  induction k with
  | zero =>
    refine ⟨rfl, rfl, rfl, fun d ↦ ?_⟩
    change χ' d 0 = χ d 0 + (χ' d 0 - χ d 0)
    rw [add_sub_cancel]
  | succ k ih =>
    have hk' := Nat.lt_of_succ_lt hk
    have ha := ih hk'
    obtain ⟨ht, hr⟩ := holding_eq_enlarge hw hc hχ e m n hgt hoff hjm hk' ha
    obtain ⟨hp, hl, hj, he⟩ := ha
    have hs := admissible_skeleton (hG := hG) (ρ := ρ) hw hc (fun d i ↦ (hχ d i).le) k
    have hw' (v : V) : 0 < w ((S k).localTime v) := hw _ ((hc v).trans (hs.2 v))
    have hpos := hstrict (k+1) hk
    rw [skeleton_succ] at hpos
    have hn := earlier_next hp hl hw' hr ht hpos
    rw [skeleton_succ, skeleton_succ]
    unfold agreeBefore
    simp only [SkeletonState.step, hp, hl, hj, ht, hn, true_and]
    intro d
    by_cases hd : d.fst = (S k).pos
    · by_cases hj' : d.snd = ((S k).next hG w : V)
      · simp only [ite_eq_left hd, ite_eq_left hj', ite_eq_left (And.intro hd hj')]
        ring
      · simp only [ite_eq_left hd, ite_eq_right hj', ite_eq_right (not_and_of_not_right _ hj'), he]
        ring
    · simp only [ite_eq_right hd, ite_eq_right (not_and_of_not_left _ hd), he]

/-- Increasing a clock that has a zero residual at the first tie leaves
a residual exactly equal to the increase. No condition is imposed on
how many other clocks realise the same minimum at this jump. -/
theorem residual_eq_sub_of_enlarge (hstrict : ∀ k < n, ∀ d, 0 < (S k).residual d)
    (hjm : (S n).jumps e = m) (hz : (S n).residual e = 0) :
    (U n).residual e = χ' e m - χ e m := by
  classical
  cases n with
  | zero => exact ((hχ e 0).ne' hz).elim
  | succ k =>
    have ha := agree_enlarge hw hc hχ e m (k+1) hgt hoff hstrict hjm (Nat.lt_succ_self k)
    have ht := (holding_eq_enlarge hw hc hχ e m (k+1) hgt hoff hjm (Nat.lt_succ_self k) ha).1
    obtain ⟨hp, hl, _, he⟩ := ha
    rw [skeleton_succ] at hz hjm ⊢
    have hf : e.fst = (S k).pos := by
      by_contra h
      simp only [SkeletonState.step, ite_eq_right h] at hz
      exact (hstrict k (Nat.lt_succ_self k) e).ne' hz
    have hn : e.snd ≠ ((S k).next hG w : V) := by
      intro h
      simp only [SkeletonState.step, ite_eq_left hf, ite_eq_left h] at hz
      exact (hχ _ _).ne' hz
    simp only [SkeletonState.step, ite_eq_right (not_and_of_not_right _ hn)] at hjm
    simp only [SkeletonState.step, ite_eq_left hf, ite_eq_right hn] at hz
    have hdiff : (U k).residual e -
        w ((U k).localTime e.snd) * (U k).holdingTime hG w = χ' e m - χ e m := by
      rw [hl, ht, he, hjm, sub_eq_zero.mp hz]
      ring
    have hfu : e.fst = (U k).pos := hf.trans hp.symm
    have hnu : e.snd ≠ ((U k).next hG w : V) := by
      intro h
      have hs := admissible_skeleton (hG := hG) (ρ := ρ) hw hc (fun d i ↦ (hχ d i).le) k
      have hu' (v : V) : 0 < w ((U k).localTime v) := by
        rw [hl]
        exact hw _ ((hc v).trans (hs.2 v))
      rw [edge_time_eq hu' e hfu h, sub_self] at hdiff
      exact (sub_pos.mpr hgt).ne hdiff
    simp only [SkeletonState.step, ite_eq_left hfu, ite_eq_right hnu, hdiff]

end NonlinearVRJP
