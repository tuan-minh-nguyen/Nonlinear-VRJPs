/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.PositionPath
public import NonlinearVRJP.Construction.ResidualPos

/-!
# Sample paths up to explosion

For Proposition 2.1 (`paper/main.tex`, lines 99–113 and 271–311), we work at
times t for which some jump occurs strictly after t. On this interval we
identify the occupation times, the left limits and the endpoints of every
jump. We require no upper bound on the initial local times.
-/

public section

open SimpleGraph MeasureTheory ProbabilityTheory Set Filter Topology

namespace NonlinearVRJP

/-- For a positive measurable weight, almost surely all holding times are positive. -/
theorem ae_strictMono_skeleton_time_of_measurable {V Ω : Type*}
    [Nontrivial V] {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected)
    {w : ℝ → ℝ} {ℓ : V → ℝ} {c : ℝ}
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : Measurable (fun t ↦ w (max c t)))
    (hc : ∀ v, c ≤ ℓ v) (ρ : V) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, StrictMono (fun n ↦ (skeleton (neighborSet_nonempty_of_connected hconn)
      w ℓ ρ (fun e k ↦ χ e k ω) n).time) := by
  filter_upwards [ae_residual_pos_of_measurable hconn hw hm hc ρ P χ hind hlaw,
    ae_clock_regular hconn P χ hind hlaw] with ω hω hreg
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hs := admissible_skeleton (hG := neighborSet_nonempty_of_connected hconn)
    (ρ := ρ) hw hc hreg.1 n
  simp only [skeleton_succ_time]
  exact lt_add_of_pos_right _ (div_pos (hω n _) (hw _ ((hc _).trans (hs.2 _))))

section Path

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ} (hw : ∀ t, c ≤ t → 0 < w t)
  (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e n, 0 ≤ χ e n)
  (hs : StrictMono (fun n ↦ (skeleton hG w ℓ ρ χ n).time))

local notation "S" => skeleton hG w ℓ ρ χ
local notation "X" => position hG w ℓ ρ χ
local notation "L" => localTime hG w ℓ ρ χ

/-- A holding interval containing t exists whenever t precedes some jump. -/
theorem exists_holding_interval_before_explosion {τ : ℕ → ℝ} (hτ : τ 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) (hbefore : ∃ n, t < τ n) :
    ∃ n, τ n ≤ t ∧ t < τ (n+1) := by
  have hp := (Nat.find_pos hbefore).mpr (show ¬ t < τ 0 by rwa [hτ, not_lt])
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  exact ⟨n, le_of_not_gt (Nat.find_min hbefore (by rw [hn]; exact n.lt_succ_self)),
    by simpa only [hn] using Nat.find_spec hbefore⟩

private lemma holding_interval_left_before {τ : ℕ → ℝ} (hτ : τ 0 = 0)
    {t : ℝ} (ht : 0 < t) (hbefore : ∃ n, t < τ n) :
    ∃ n, τ n < t ∧ t ≤ τ (n+1) := by
  have h : ∃ n, t ≤ τ n := hbefore.imp fun _ h ↦ h.le
  have hp := (Nat.find_pos h).mpr (show ¬ t ≤ τ 0 by rwa [hτ, not_le])
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  exact ⟨n, lt_of_not_ge (Nat.find_min h (by rw [hn]; exact n.lt_succ_self)),
    by simpa only [hn] using Nat.find_spec h⟩

include hw hc hχ

section Occupation

variable [DecidableEq V]

private lemma occupation_step_before_explosion (i : V) (n : ℕ) {t : ℝ}
    (hl : (S n).time ≤ t) (hu : t ≤ (S (n+1)).time) :
    IntervalIntegrable (fun u ↦ if X u = i then (1 : ℝ) else 0) volume (S n).time t ∧
    (∫ u in (S n).time..t, if X u = i then (1 : ℝ) else 0) = L i t - (S n).localTime i := by
  let a := if (S n).pos = i then (1 : ℝ) else 0
  have he : EqOn (fun u ↦ a) (fun u ↦ if X u = i then (1 : ℝ) else 0) (Ioo (S n).time t) := by
    intro u h
    dsimp only
    rw [position_between_jumps hw hc hχ h.1.le (h.2.trans_le hu)]
  constructor
  · refine (intervalIntegrable_const (c := a)).congr_uIoo ?_
    rwa [uIoo_of_le hl]
  · rw [← intervalIntegral.integral_congr_Ioo_of_le hl he, intervalIntegral.integral_const,
      smul_eq_mul, localTime_between_jumps hw hc hχ hl hu, add_sub_cancel_left]
    unfold a
    split <;> simp

private lemma occupation_before_explosion (i : V) {t : ℝ}
    (ht : 0 ≤ t) (hbefore : ∃ n, t < (S n).time) :
    IntervalIntegrable (fun u ↦ if X u = i then (1 : ℝ) else 0) volume 0 t ∧
    L i t = ℓ i + ∫ u in (0 : ℝ)..t, if X u = i then (1 : ℝ) else 0 := by
  let f := fun u ↦ if X u = i then (1 : ℝ) else 0
  have hfull (n : ℕ) : IntervalIntegrable f volume 0 (S n).time ∧
      (S n).localTime i = ℓ i + ∫ u in (0 : ℝ)..(S n).time, f u := by
    induction n with
    | zero => exact ⟨IntervalIntegrable.refl, by simp [SkeletonState.init]⟩
    | succ n ih =>
      obtain ⟨hi, he⟩ := occupation_step_before_explosion (hG := hG) (ρ := ρ) hw hc hχ i n
        (monotone_skeleton_time hw hc hχ (Nat.le_succ n)) le_rfl
      rw [localTime_skeleton_time hw hc hχ] at he
      refine ⟨ih.1.trans hi, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 hi,
        ← add_assoc, ← ih.2, he, add_sub_cancel]
  obtain ⟨n, hl, hu⟩ := exists_holding_interval_before_explosion
    (τ := fun n ↦ (S n).time) rfl ht hbefore
  obtain ⟨hi, he⟩ := occupation_step_before_explosion hw hc hχ i n hl hu.le
  obtain ⟨hfi, hfe⟩ := hfull n
  refine ⟨hfi.trans hi, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hfi hi,
    ← add_assoc, ← hfe, he, add_sub_cancel]

/-- Occupation of a vertex is integrable on every compact interval before explosion. -/
theorem intervalIntegrable_before_explosion (i : V) {t : ℝ}
    (ht : 0 ≤ t) (hbefore : ∃ n, t < (S n).time) :
    IntervalIntegrable (fun u ↦ if X u = i then (1 : ℝ) else 0) volume 0 t :=
  (occupation_before_explosion hw hc hχ i ht hbefore).1

/-- The occupation formula in Section 1, up to the explosion time. -/
theorem localTime_eq_integral_before_explosion (i : V) {t : ℝ}
    (ht : 0 ≤ t) (hbefore : ∃ n, t < (S n).time) :
    L i t = ℓ i + ∫ u in (0 : ℝ)..t, if X u = i then (1 : ℝ) else 0 :=
  (occupation_before_explosion hw hc hχ i ht hbefore).2

end Occupation

/-- The position is constant on a right neighbourhood of every time before explosion. -/
theorem position_eventually_eq_right_before_explosion {t : ℝ}
    (ht : 0 ≤ t) (hbefore : ∃ n, t < (S n).time) :
    ∀ᶠ u in 𝓝[≥] t, X u = X t := by
  obtain ⟨n, hl, hu⟩ := exists_holding_interval_before_explosion
    (τ := fun n ↦ (S n).time) rfl ht hbefore
  filter_upwards [Ico_mem_nhdsGE hu] with u h
  exact (position_between_jumps hw hc hχ (hl.trans h.1) h.2).trans
    (position_between_jumps hw hc hχ hl hu).symm

/-- At a positive time before explosion there is a constant left neighbourhood. -/
theorem position_eventually_eq_left_before_explosion {t : ℝ}
    (ht : 0 < t) (hbefore : ∃ n, t < (S n).time) :
    ∃ j, ∀ᶠ u in 𝓝[<] t, X u = j := by
  obtain ⟨n, hl, hu⟩ := holding_interval_left_before
    (τ := fun n ↦ (S n).time) rfl ht hbefore
  refine ⟨(S n).pos, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hl] with u h
  exact position_between_jumps hw hc hχ h.1.le (h.2.trans_le hu)

include hs

/-- The process at successive jump times visits adjacent vertices. -/
theorem position_adj_succ_of_strictMono (n : ℕ) :
    G.Adj (X (S n).time) (X (S (n+1)).time) := by
  rw [position_between_jumps hw hc hχ le_rfl (hs (Nat.lt_succ_self n)),
    position_between_jumps hw hc hχ le_rfl (hs (Nat.lt_succ_self (n+1)))]
  exact adj_skeleton_pos_succ hG w ℓ ρ χ n

variable [TopologicalSpace V] [T2Space V]

/-- Before explosion, the discontinuities are exactly the positive jump times
and the process jumps to a neighbour at each such time. -/
theorem position_jump_iff_before_explosion {t : ℝ}
    (ht : 0 < t) (hbefore : ∃ n, t < (S n).time) :
    (Function.leftLim X t ≠ X t ↔ ∃ n : ℕ, t = (S (n+1)).time) ∧
    (Function.leftLim X t ≠ X t → G.Adj (Function.leftLim X t) (X t)) := by
  have hedge (n : ℕ) : G.Adj (Function.leftLim X (S (n+1)).time) (X (S (n+1)).time) := by
    obtain ⟨hl, hr⟩ := position_at_jump hw hc hχ hs n
    rw [hl, hr]
    exact adj_skeleton_pos_succ hG w ℓ ρ χ n
  have hex (h : Function.leftLim X t ≠ X t) : ∃ n : ℕ, t = (S (n+1)).time := by
    obtain ⟨n, hl, hu⟩ := holding_interval_left_before
      (τ := fun n ↦ (S n).time) rfl ht hbefore
    refine ⟨n, hu.eq_or_lt.resolve_right fun hlt ↦ h ?_⟩
    have htend : Tendsto X (𝓝[<] t) (𝓝 (S n).pos) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hl] with u h
      exact (position_between_jumps hw hc hχ h.1.le (h.2.trans_le hu)).symm
    exact (leftLim_eq_of_tendsto htend).trans (position_between_jumps hw hc hχ hl.le hlt).symm
  refine ⟨⟨hex, ?_⟩, ?_⟩
  · rintro ⟨n, rfl⟩
    exact (hedge n).ne
  · intro h
    obtain ⟨n, rfl⟩ := hex h
    exact hedge n

end Path

open Classical in
/-- Sample paths in Proposition 2.1 (`paper/main.tex`, lines 99–113 and 271–275).
We work simultaneously at every nonnegative time strictly before explosion.
The position is right-continuous and has a left limit at each positive time.
We also identify the jump times, adjacent endpoints and occupation times. -/
theorem ae_position_before_explosion {V Ω : Type*} [TopologicalSpace V] [T2Space V]
    [Nontrivial V] {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected)
    {w : ℝ → ℝ} {ℓ : V → ℝ} {c : ℝ}
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : Measurable (fun t ↦ w (max c t)))
    (hc : ∀ v, c ≤ ℓ v) (ρ : V) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∀ᵐ ω ∂P,
      let g := neighborSet_nonempty_of_connected hconn
      let Y := fun e k ↦ χ e k ω
      let X := position g w ℓ ρ Y
      let τ := fun n ↦ (skeleton g w ℓ ρ Y n).time
      StrictMono τ ∧ X 0 = ρ ∧
      (∀ n, G.Adj (X (τ n)) (X (τ (n+1)))) ∧
      ∀ t, 0 ≤ t → (∃ n, t < τ n) →
        ContinuousWithinAt X (Ici t) t ∧
        (0 < t → (∃ j, Tendsto X (𝓝[<] t) (𝓝 j)) ∧
          (Function.leftLim X t ≠ X t ↔ ∃ n, t = τ (n+1)) ∧
          (Function.leftLim X t ≠ X t → G.Adj (Function.leftLim X t) (X t))) ∧
        ∀ i, localTime g w ℓ ρ Y i t =
          ℓ i + ∫ u in (0 : ℝ)..t, if X u = i then (1 : ℝ) else 0 := by
  filter_upwards [ae_clock_regular hconn P χ hind hlaw,
    ae_strictMono_skeleton_time_of_measurable hconn hw hm hc ρ P χ hind hlaw] with ω hω hs
  intro g Y X τ
  refine ⟨hs, position_between_jumps hw hc hω.1 (n := 0) le_rfl (hs (Nat.lt_succ_self 0)),
    position_adj_succ_of_strictMono hw hc hω.1 hs, ?_⟩
  intro t ht hbefore
  refine ⟨?_, ?_, fun i ↦ localTime_eq_integral_before_explosion hw hc hω.1 i ht hbefore⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [position_eventually_eq_right_before_explosion
      (hG := g) (ρ := ρ) hw hc hω.1 ht hbefore] with u hu
    exact hu.symm
  · intro ht'
    obtain ⟨j, hj⟩ := position_eventually_eq_left_before_explosion
      (hG := g) (ρ := ρ) hw hc hω.1 ht' hbefore
    exact ⟨⟨j, tendsto_const_nhds.congr' (hj.mono fun _ h ↦ h.symm)⟩,
      position_jump_iff_before_explosion hw hc hω.1 hs ht' hbefore⟩

end NonlinearVRJP
