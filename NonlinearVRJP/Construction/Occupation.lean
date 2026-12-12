/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.IntegratedRate
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Position and integration with respect to local time

For the change of variable in Proposition 5.2 (`paper/main.tex`, lines 948–951),
we consider the successive holding intervals in the construction of the process
(lines 225–266). On each such interval, the local time at the current vertex
increases at unit speed and the other local times are constant.
-/

@[expose] public section

noncomputable section

open SimpleGraph Filter MeasureTheory Set

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

open Classical in
/-- The position at time `t` on each half-open holding interval. We set the
position to `ρ` when `t` belongs to no such interval. -/
def position (hG : ∀ v, (G.neighborSet v).Nonempty) (w : ℝ → ℝ) (ℓ : V → ℝ) (ρ : V)
    (χ : G.Dart → ℕ → ℝ) (t : ℝ) : V :=
  if h : ∃ n : ℕ, (skeleton hG w ℓ ρ χ n).time ≤ t ∧
      t < (skeleton hG w ℓ ρ χ (n+1)).time then
    (skeleton hG w ℓ ρ χ h.choose).pos
  else ρ

variable {hG : ∀ v, (G.neighborSet v).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ} {c : ℝ}

local notation "S" => skeleton hG w ℓ ρ χ
local notation "L" => localTime hG w ℓ ρ χ
local notation "X" => position hG w ℓ ρ χ

variable (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e k, 0 ≤ χ e k)

include hw hc hχ

/-- We identify the position on a holding interval, allowing zero holding
times elsewhere. -/
theorem position_between_jumps {n : ℕ} {t : ℝ}
    (hl : (S n).time ≤ t) (hu : t < (S (n+1)).time) : X t = (S n).pos := by
  have h : ∃ m : ℕ, (S m).time ≤ t ∧ t < (S (m+1)).time := ⟨n, hl, hu⟩
  have hmono := monotone_skeleton_time (hG := hG) (ρ := ρ) hw hc hχ
  have he : h.choose = n := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt fun hlt ↦ hu.not_ge ((hmono hlt).trans h.choose_spec.1)
    · exact Nat.le_of_not_gt fun hlt ↦ h.choose_spec.2.not_ge ((hmono hlt).trans hl)
  rw [position, dite_eq_left h, he]

/-- For a function continuous in time at each fixed vertex, we can integrate
its values along the path on any finite time interval starting at zero. -/
theorem intervalIntegrable_position (htend : Tendsto (fun n ↦ (S n).time) atTop atTop)
    {t : ℝ} (ht : 0 ≤ t) {F : V → ℝ → ℝ} (hF : ∀ i, ContinuousOn (F i) (Ici 0)) :
    IntervalIntegrable (fun u ↦ F (X u) u) volume 0 t := by
  have hmono := monotone_skeleton_time (hG := hG) (ρ := ρ) hw hc hχ
  have hstep (n) (s : ℝ) (hl : (S n).time ≤ s) (hu : s ≤ (S (n+1)).time) :
      IntervalIntegrable (fun u ↦ F (X u) u) volume (S n).time s := by
    have h₀ : 0 ≤ (S n).time := hmono (Nat.zero_le n)
    have hcont := (hF (S n).pos).mono (show Icc (S n).time s ⊆ Ici 0 from
      fun _ h ↦ h₀.trans h.1)
    refine (hcont.intervalIntegrable_of_Icc hl).congr_uIoo ?_
    rw [uIoo_of_le hl]
    intro u h
    exact congrArg (fun v ↦ F v u) (position_between_jumps hw hc hχ h.1.le
      (h.2.trans_le hu)).symm
  have hfull (n : ℕ) : IntervalIntegrable (fun u ↦ F (X u) u) volume 0 (S n).time := by
    induction n with
    | zero => exact IntervalIntegrable.refl
    | succ n ih => exact ih.trans (hstep n _ (hmono (Nat.le_succ n)) le_rfl)
  obtain ⟨n, _, hl, hu⟩ := htend.exists_le_lt_succ (a := 0) (x := t) ht
  exact (hfull n).trans (hstep n t hl hu.le)

variable [DecidableEq V]

/-- The integrand in the occupation formula is interval integrable. -/
theorem intervalIntegrable_occupation (htend : Tendsto (fun n ↦ (S n).time) atTop atTop)
    (i : V) {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ} (hf : ContinuousOn f (Ici c)) :
    IntervalIntegrable (fun u ↦ if X u = i then f (L i u) else 0) volume 0 t := by
  refine intervalIntegrable_position hw hc hχ htend ht
    (F := fun j u ↦ if j = i then f (L i u) else 0) ?_
  intro j
  by_cases hj : j = i
  · simp only [ite_eq_left hj]
    exact hf.comp (lipschitzWith_localTime hw hc hχ i).continuous.continuousOn
      (fun u hu ↦ (hc i).trans (localTime_mem_Icc hw hc hχ i hu).1)
  · simp only [ite_eq_right hj]
    exact continuousOn_const

private lemma integral_occupation_step (i : V) (f : ℝ → ℝ) {n : ℕ} {t : ℝ}
    (hl : (S n).time ≤ t) (hu : t ≤ (S (n+1)).time) :
    (∫ u in (S n).time..t, if X u = i then f (L i u) else 0) =
      ∫ v in (S n).localTime i..L i t, f v := by
  have hpos (u) (h : u ∈ Ioo (S n).time t) : X u = (S n).pos :=
    position_between_jumps hw hc hχ h.1.le (h.2.trans_le hu)
  rw [localTime_between_jumps hw hc hχ hl hu]
  by_cases hi : (S n).pos = i
  · rw [ite_eq_left hi]
    let d := (S n).localTime i - (S n).time
    calc
      _ = ∫ u in (S n).time..t, f (u + d) := by
        refine intervalIntegral.integral_congr_Ioo_of_le hl ?_
        intro u h
        dsimp only
        rw [hpos u h, ite_eq_left hi, localTime_between_jumps hw hc hχ h.1.le
          (h.2.le.trans hu), ite_eq_left hi]
        unfold d
        congr 1
        ring
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_right]
        unfold d
        rw [add_sub_cancel, show t + ((S n).localTime i - (S n).time) =
          (S n).localTime i + (t - (S n).time) by ring]
  · rw [ite_eq_right hi, add_zero, intervalIntegral.integral_same]
    refine (intervalIntegral.integral_congr_Ioo_of_le (g := fun _ ↦ 0) hl ?_).trans
      intervalIntegral.integral_zero
    intro u h
    exact ite_eq_right (fun he ↦ hi ((hpos u h).symm.trans he))

/-- Occupation formula for a vertex `i`. We integrate a continuous function
of its local time over the times spent at `i`. -/
theorem integral_occupation (htend : Tendsto (fun n ↦ (S n).time) atTop atTop)
    (i : V) {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ} (hf : ContinuousOn f (Ici c)) :
    (∫ u in (0 : ℝ)..t, if X u = i then f (L i u) else 0) =
      ∫ v in ℓ i..L i t, f v := by
  let H (u : ℝ) := if X u = i then f (L i u) else 0
  have hmono := monotone_skeleton_time (hG := hG) (ρ := ρ) hw hc hχ
  have hH {s : ℝ} (hs : 0 ≤ s) : IntervalIntegrable H volume 0 s :=
    intervalIntegrable_occupation hw hc hχ htend i hs hf
  have hF {v : ℝ} (hv : ℓ i ≤ v) : IntervalIntegrable f volume (ℓ i) v :=
    ContinuousOn.intervalIntegrable_of_Icc hv
      (hf.mono fun _ h ↦ (hc i).trans h.1)
  have hstep (n : ℕ) (s : ℝ) (hl : (S n).time ≤ s) (hu : s ≤ (S (n+1)).time)
      (hpre : (∫ u in (0 : ℝ)..(S n).time, H u) = ∫ v in ℓ i..(S n).localTime i, f v) :
      (∫ u in (0 : ℝ)..s, H u) = ∫ v in ℓ i..L i s, f v := by
    have h₀ : 0 ≤ (S n).time := hmono (Nat.zero_le n)
    have h₁ := hH h₀
    have h₂ := hF ((admissible_skeleton (hG := hG) (ρ := ρ) hw hc hχ n).2 i)
    have h₃ := hF (localTime_mem_Icc (hG := hG) (ρ := ρ) hw hc hχ i (h₀.trans hl)).1
    rw [← intervalIntegral.integral_add_adjacent_intervals h₁ (h₁.symm.trans (hH (h₀.trans hl))),
      hpre, ← intervalIntegral.integral_add_adjacent_intervals h₂ (h₂.symm.trans h₃)]
    exact congrArg (_ + ·) (integral_occupation_step hw hc hχ i f hl hu)
  have hfull (n : ℕ) :
      (∫ u in (0 : ℝ)..(S n).time, H u) = ∫ v in ℓ i..(S n).localTime i, f v := by
    induction n with
    | zero =>
      change (∫ u in (0 : ℝ)..0, H u) = ∫ v in ℓ i..ℓ i, f v
      rw [intervalIntegral.integral_same, intervalIntegral.integral_same]
    | succ n ih =>
      rw [← localTime_skeleton_time hw hc hχ (n+1) i]
      exact hstep n _ (hmono (Nat.le_succ n)) le_rfl ih
  obtain ⟨n, _, hl, hu⟩ := htend.exists_le_lt_succ (a := 0) (x := t) ht
  exact hstep n t hl hu.le (hfull n)

end NonlinearVRJP
