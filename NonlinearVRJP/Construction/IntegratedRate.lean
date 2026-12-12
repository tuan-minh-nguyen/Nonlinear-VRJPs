/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.EdgeClocks
public import NonlinearVRJP.Construction.LocalTime

/-!
# Integrated jump rates at arbitrary times

Between successive jumps only the local time at the current vertex can increase.
Thus we can stop each directed edge clock at a real time without a discretisation
error. We compare the rate accumulated over an interval with the increase in the
local time at the tail, using the rates at the two endpoints. See `paper/main.tex`,
lines 225–266 and 1756–1766.
-/

@[expose] public section

noncomputable section

open SimpleGraph Finset Filter
namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ} {c : ℝ}

section
variable (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
  (hχ : ∀ e k, 0 ≤ χ e k)

include hw hc hχ

open Classical in
theorem localTime_between_jumps {n : ℕ} {t : ℝ}
    (hl : (skeleton hG w ℓ ρ χ n).time ≤ t) (hu : t ≤ (skeleton hG w ℓ ρ χ (n+1)).time)
    (v : V) :
    localTime hG w ℓ ρ χ v t = (skeleton hG w ℓ ρ χ n).localTime v +
      if (skeleton hG w ℓ ρ χ n).pos = v then t - (skeleton hG w ℓ ρ χ n).time else 0 := by
  let S := skeleton hG w ℓ ρ χ
  have hmono := monotone_skeleton_time (hG := hG) (ρ := ρ) hw hc hχ
  rw [localTime, tsum_eq_sum (s := range (n+1))]
  · rw [sum_range_succ, ← add_assoc, min_eq_right hu, min_eq_left hl, skeleton_localTime_eq_sum]
    congr 2
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k + 1 ≤ n := mem_range.mp hk
    have h1 : (S (k+1)).time ≤ t := (hmono hkn).trans hl
    have h2 : (S k).time ≤ t := (hmono (Nat.le_of_succ_le hkn)).trans hl
    rw [min_eq_left h1, min_eq_left h2, skeleton_succ_time, add_sub_cancel_left]
  · intro k hk
    have hk' : n + 1 ≤ k := Nat.le_of_not_gt (mt mem_range.mpr hk)
    have h1 : t ≤ (S k).time := hu.trans (hmono hk')
    have h2 : t ≤ (S (k+1)).time := h1.trans (hmono (Nat.le_succ _))
    rw [min_eq_right h1, min_eq_right h2, sub_self, ite_self]

theorem sum_localTime [Fintype V] (htop : Tendsto
    (fun n ↦ (skeleton hG w ℓ ρ χ n).time) atTop atTop) {t : ℝ} (ht : 0 ≤ t) :
    ∑ v, localTime hG w ℓ ρ χ v t = ∑ v, ℓ v + t := by
  classical
  obtain ⟨n, _, hl, hu⟩ := htop.exists_le_lt_succ (a := 0) (x := t) ht
  simp_rw [localTime_between_jumps hw hc hχ hl hu.le]
  rw [sum_add_distrib, sum_skeleton_localTime, sum_ite_eq, ite_eq_left (mem_univ _)]
  ring

private theorem localTime_step_bounds {n : ℕ} {t : ℝ}
    (hl : (skeleton hG w ℓ ρ χ n).time ≤ t) (hu : t ≤ (skeleton hG w ℓ ρ χ (n+1)).time)
    (v : V) :
    (skeleton hG w ℓ ρ χ n).localTime v ≤ localTime hG w ℓ ρ χ v t ∧
    localTime hG w ℓ ρ χ v t ≤ (skeleton hG w ℓ ρ χ (n+1)).localTime v := by
  rw [← localTime_skeleton_time hw hc hχ n v, ← localTime_skeleton_time hw hc hχ (n+1) v]
  exact ⟨sub_nonneg.mp (localTime_sub_mem_Icc hw hc hχ v hl).1,
    sub_nonneg.mp (localTime_sub_mem_Icc hw hc hχ v hu).1⟩

private theorem consumed_succ (e : G.Dart) (n : ℕ) :
    let S := skeleton hG w ℓ ρ χ
    (S (n+1)).consumed χ e = (S n).consumed χ e +
      w ((S n).localTime e.snd) * ((S (n+1)).localTime e.fst - (S n).localTime e.fst) := by
  dsimp only
  rw [skeleton_succ]
  exact SkeletonState.consumed_step hG χ hw hc (admissible_skeleton hw hc hχ n) e

/-- Even after completing this holding interval, no part of the next clock is used. -/
private theorem consumed_succ_le (e : G.Dart) (n : ℕ) :
    (skeleton hG w ℓ ρ χ (n+1)).consumed χ e ≤
      ∑ k ∈ range ((skeleton hG w ℓ ρ χ n).jumps e + 1), χ e k := by
  classical
  by_cases he : e.fst = (skeleton hG w ℓ ρ χ n).pos ∧
      e.snd = (skeleton hG w ℓ ρ χ (n+1)).pos
  · rw [skeleton_succ_pos] at he
    rw [skeleton_succ]
    simp only [SkeletonState.consumed, SkeletonState.step, ite_eq_left he.1, ite_eq_left he.2,
      ite_eq_left he, sum_range_succ, add_sub_cancel_right, le_refl]
  · have h := (skeleton_consumed_bounds (hG := hG) (ρ := ρ) hw hc hχ e (n+1)).2
    rw [skeleton_jumps_succ, ite_eq_right he] at h
    exact h

end

/-- Rate already accumulated by time `t` on a directed edge during and before
the holding interval with index `n`. -/
def rateAt (hG : ∀ v, (G.neighborSet v).Nonempty) (w : ℝ → ℝ) (ℓ : V → ℝ) (ρ : V)
    (χ : G.Dart → ℕ → ℝ) (e : G.Dart) (n : ℕ) (t : ℝ) : ℝ :=
  let s := skeleton hG w ℓ ρ χ n
  s.consumed χ e + w (s.localTime e.snd) * (localTime hG w ℓ ρ χ e.fst t - s.localTime e.fst)

section
variable (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
  (hχ : ∀ e k, 0 ≤ χ e k)
include hw hc hχ

theorem rateAt_clock_bounds (e : G.Dart) {n : ℕ} {t : ℝ}
    (hl : (skeleton hG w ℓ ρ χ n).time ≤ t) (hu : t ≤ (skeleton hG w ℓ ρ χ (n+1)).time) :
    let m := (skeleton hG w ℓ ρ χ n).jumps e
    (∑ k ∈ range m, χ e k) ≤ rateAt hG w ℓ ρ χ e n t ∧
      rateAt hG w ℓ ρ χ e n t ≤ ∑ k ∈ range (m+1), χ e k := by
  have hp := hw _ ((hc e.snd).trans ((admissible_skeleton (hG := hG) (ρ := ρ) hw hc hχ n).2 _))
  obtain ⟨h₁,h₂⟩ := localTime_step_bounds hw hc hχ hl hu e.fst
  constructor
  · exact (skeleton_consumed_bounds hw hc hχ e n).1.trans
      (le_add_of_nonneg_right (mul_nonneg hp.le (sub_nonneg.mpr h₁)))
  · refine le_trans ?_ (consumed_succ_le (hG := hG) (ρ := ρ) hw hc hχ e n)
    rw [consumed_succ hw hc hχ]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub h₂ le_rfl) hp.le)

theorem rateAt_le (hm : MonotoneOn w (Set.Ici c)) (e : G.Dart) {n : ℕ} {t : ℝ}
    (hl : (skeleton hG w ℓ ρ χ n).time ≤ t) (hu : t ≤ (skeleton hG w ℓ ρ χ (n+1)).time) :
    let L := localTime hG w ℓ ρ χ
    rateAt hG w ℓ ρ χ e n t ≤ w (L e.snd t) * (L e.fst t - ℓ e.fst) := by
  have hs := admissible_skeleton (hG := hG) (ρ := ρ) hw hc hχ n
  have h₁ := (localTime_step_bounds hw hc hχ hl hu e.fst).1
  have h₂ := (localTime_step_bounds hw hc hχ hl hu e.snd).1
  have h₃ := (hc e.snd).trans (hs.2 _)
  dsimp only [rateAt]
  refine (add_le_add_left (skeleton_consumed_comparison hw hm hc hχ e n).2 _).trans ?_
  rw [← mul_add, add_comm (_ - ℓ e.fst), sub_add_sub_cancel]
  exact mul_le_mul_of_nonneg_right (hm h₃ (h₃.trans h₂) h₂)
    (sub_nonneg.mpr ((hs.2 _).trans h₁))

end

private lemma combine_bounds {p q x y z a b d : ℝ}
    (h : p * (y - x) ≤ b - a ∧ b - a ≤ q * (y - x))
    (h' : p * (z - y) ≤ d - b ∧ d - b ≤ q * (z - y)) :
    p * (z - x) ≤ d - a ∧ d - a ≤ q * (z - x) := by
  rw [← sub_add_sub_cancel z y x, ← sub_add_sub_cancel d b a, mul_add, mul_add]
  exact ⟨add_le_add h'.1 h.1, add_le_add h'.2 h.2⟩

private lemma bounds_of_step {p q x y a b r : ℝ} (hxy : x ≤ y)
    (hl : x = y ∨ p ≤ r) (hu : r ≤ q) (he : b - a = r * (y - x)) :
    p * (y - x) ≤ b - a ∧ b - a ≤ q * (y - x) := by
  rw [he]
  rcases hl with rfl | hp
  · simp
  · exact ⟨mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hxy),
      mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hxy)⟩

/-- Integrated rates on any interval, including two incomplete holding intervals. -/
theorem rateAt_sub_bounds (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
    (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e k, 0 ≤ χ e k)
    (e : G.Dart) {m n : ℕ} {s t : ℝ} (hst : s ≤ t)
    (hms : (skeleton hG w ℓ ρ χ m).time ≤ s) (hsm : s < (skeleton hG w ℓ ρ χ (m+1)).time)
    (hnt : (skeleton hG w ℓ ρ χ n).time ≤ t) (htn : t < (skeleton hG w ℓ ρ χ (n+1)).time) :
    let L := localTime hG w ℓ ρ χ
    let H := rateAt hG w ℓ ρ χ e
    w (L e.snd s) * (L e.fst t - L e.fst s) ≤ H n t - H m s ∧
      H n t - H m s ≤ w (L e.snd t) * (L e.fst t - L e.fst s) := by
  classical
  let S := skeleton hG w ℓ ρ χ
  let L := localTime hG w ℓ ρ χ
  let H := rateAt hG w ℓ ρ χ e
  let a (k : ℕ) := (S k).localTime e.fst
  let b (k : ℕ) := w ((S k).localTime e.snd)
  let d (k : ℕ) := (S k).consumed χ e
  let p := w (L e.snd s)
  let q := w (L e.snd t)
  have ha : Monotone a := monotone_skeleton_localTime hw hc hχ _
  have hb (k : ℕ) : c ≤ (S k).localTime e.snd :=
    (hc _).trans ((admissible_skeleton hw hc hχ k).2 _)
  have hs := localTime_step_bounds hw hc hχ hms hsm.le
  have ht := localTime_step_bounds hw hc hχ hnt htn.le
  have hmn : m ≤ n := by
    by_contra! h
    exact htn.not_ge ((monotone_skeleton_time hw hc hχ h).trans (hms.trans hst))
  have hu (k : ℕ) (hk : k ≤ n) : b k ≤ q := by
    have h := (monotone_skeleton_localTime hw hc hχ e.snd hk).trans (ht e.snd).1
    exact hm (hb k) ((hb k).trans h) h
  have hl (k : ℕ) (hk : m + 1 ≤ k) : p ≤ b k :=
    hm ((hb m).trans (hs e.snd).1) (hb k)
      ((hs e.snd).2.trans (monotone_skeleton_localTime hw hc hχ e.snd hk))
  have hfirst : a (m+1) = a m ∨ p = b m := by
    by_cases hi : e.fst = (S m).pos
    · right
      have hj : (S m).pos ≠ e.snd := hi ▸ e.adj.ne
      unfold p b L
      rw [localTime_between_jumps hw hc hχ hms hsm.le, ite_eq_right hj, add_zero]
    · left
      unfold a S
      rw [skeleton_succ_localTime, Function.update_of_ne hi]
  have hd (k : ℕ) : d (k+1) = d k + b k * (a (k+1) - a k) := consumed_succ hw hc hχ e k
  change p * (L e.fst t - L e.fst s) ≤ H n t - H m s ∧
    H n t - H m s ≤ q * (L e.fst t - L e.fst s)
  rcases hmn.eq_or_lt with rfl | hlt
  · refine bounds_of_step (r := b m) (sub_nonneg.mp
      (localTime_sub_mem_Icc hw hc hχ e.fst hst).1) ?_ (hu m le_rfl) ?_
    · rcases hfirst with he | he
      · exact Or.inl (le_antisymm ((hs e.fst).2.trans (he.le.trans (ht e.fst).1))
          ((ht e.fst).2.trans (he.le.trans (hs e.fst).1)))
      · exact Or.inr he.le
    · show d m + b m * (L e.fst t - a m) - (d m + b m * (L e.fst s - a m)) = _
      ring
  · have hpiece (k : ℕ) (hk : m + 1 ≤ k) (hkn : k ≤ n) :
        p * (a k - L e.fst s) ≤ d k - H m s ∧
        d k - H m s ≤ q * (a k - L e.fst s) := by
      induction k, hk using Nat.le_induction with
      | base =>
        refine bounds_of_step (r := b m) (hs e.fst).2 ?_ (hu m hlt.le) ?_
        · rcases hfirst with he | he
          · exact Or.inl (le_antisymm (hs e.fst).2 (he.le.trans (hs e.fst).1))
          · exact Or.inr he.le
        · rw [hd]
          change _ - (d m + b m * (L e.fst s - a m)) = _
          ring
      | succ k hmk ih =>
        have hkn' := Nat.le_of_succ_le hkn
        refine combine_bounds (ih hkn') (bounds_of_step (ha (Nat.le_succ k))
          (Or.inr (hl k hmk)) (hu k hkn') ?_)
        rw [hd, add_sub_cancel_left]
    refine combine_bounds (hpiece n hlt le_rfl) (bounds_of_step (ht e.fst).1
      (Or.inr (hl n hlt)) (hu n le_rfl) ?_)
    exact add_sub_cancel_left _ _

end NonlinearVRJP
