/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.Decomposition
public import NonlinearVRJP.Construction.PositionPath
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Sample paths and jumps of the compensated process

In Proposition 5.1(a) and the proofs of Propositions 5.5 and 5.7
(`paper/main.tex`, lines 882–888, 1247–1264 and 1566–1576), the
compensating integral is continuous. We identify both one-sided limits
of the compensated process, including at times when the holding time is
zero for some intermediate vertices. We extend each process to negative
times by its value at zero.
-/

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set

namespace NonlinearVRJP

open Poisson

/-- The jump of a process on the nonnegative half-line, with zero jump at zero. -/
def jumpAt (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  f (max s 0) - Function.leftLim (fun u ↦ f (max u 0)) s

theorem jumpAt_eq_zero_of_nonpos (f : ℝ → ℝ) {s : ℝ} (hs : s ≤ 0) : jumpAt f s = 0 := by
  have h : Tendsto (fun u ↦ f (max u 0)) (𝓝[<] s) (𝓝 (f 0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [max_eq_right ((le_of_lt hu).trans hs)]
  rw [jumpAt, leftLim_eq_of_tendsto h, max_eq_right hs, sub_self]

private lemma continuousOn_primitive_nonneg {f : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → IntervalIntegrable f volume 0 t) :
    ContinuousOn (fun s ↦ ∫ u in (0 : ℝ)..s, f u) (Ici 0) := by
  intro s hs
  obtain ⟨t, ht⟩ := exists_gt s
  have h := intervalIntegral.continuousOn_primitive_interval'
    (hf t (le_trans hs ht.le)) left_mem_uIcc
  rw [uIcc_of_le (le_trans hs ht.le)] at h
  exact (h s ⟨hs, ht.le⟩).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin (Ici 0) (Iic_mem_nhds ht))

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [G.LocallyFinite] [DecidableRel G.Adj] {hG : ∀ v, (G.neighborSet v).Nonempty}
  {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ} {ρ : V} {χ : G.Dart → ℕ → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
  (hχ : ∀ e n, 0 ≤ χ e n) (hC : ContDiffOn ℝ 1 w (Ici c))
  (htend : Tendsto (fun n ↦ (skeleton hG w ℓ ρ χ n).time) atTop atTop)

local notation "S" => skeleton hG w ℓ ρ χ
local notation "X" => position hG w ℓ ρ χ
local notation "L" => localTime hG w ℓ ρ χ
local notation "R" => (fun t v ↦ w (L v t))
local notation "M" => compensatedPhi hG c w ℓ ρ χ

include hconn hw hc hχ hC htend

/-- We hold the argument of φ fixed at a vertex k, leaving the compensating
integral on the actual path. The resulting function is continuous in time. -/
private lemma exists_continuous_compensatedPhi (i j : V) :
    ∃ F : V → ℝ → ℝ, (∀ k, Continuous (F k)) ∧
      (∀ t, M i j (max t 0) = F (X (max t 0)) t) ∧
      ∀ s, 0 ≤ s → ∀ k h, F h s - F k s = phiAt G (R s) i j h - phiAt G (R s) i j k := by
  let A := fun k u ↦ phiPartial G c w i j k (fun v ↦ L v u)
  let H := fun k u ↦ gen G (R u) (phiAt G (R u) i j) k
  let B := fun u ↦ A (X u) u + H (X u) u
  have hL : Continuous (fun u v ↦ L v u) :=
    continuous_pi fun v ↦ (lipschitzWith_localTime hw hc hχ v).continuous
  have hR (v) : ContinuousOn (fun u ↦ R u v) (Ici 0) :=
    hC.continuousOn.comp (lipschitzWith_localTime hw hc hχ v).continuous.continuousOn
      fun u hu ↦ (hc v).trans (localTime_mem_Icc hw hc hχ v hu).1
  have hφ (k) : ContinuousOn (fun u ↦ phiAt G (R u) i j k) (Ici 0) :=
    (contDiffOn_phiAt hconn hw hC i j k).continuousOn.comp hL.continuousOn
      fun u hu v ↦ (hc v).trans (localTime_mem_Icc hw hc hχ v hu).1
  have hH (k) : ContinuousOn (H k) (Ici 0) :=
    continuousOn_finsetSum _ fun h _ ↦ (hR h).mul ((hφ h).sub (hφ k))
  have hB : ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t, B u) (Ici 0) := by
    apply continuousOn_primitive_nonneg
    intro t ht
    exact (intervalIntegrable_phiPartial hconn hw hc hχ hC htend i j ht).add
      (intervalIntegrable_position hw hc hχ htend ht hH)
  let F := fun (k : V) t ↦ phiAt G (R t) i j k - phiAt G (fun v ↦ w (ℓ v)) i j ρ -
    ∫ u in (0 : ℝ)..t, B u
  refine ⟨fun k t ↦ F k (max t 0), fun k ↦ ?_, fun _ ↦ rfl, ?_⟩
  · have hF : ContinuousOn (F k) (Ici 0) := ((hφ k).sub continuousOn_const).sub hB
    exact hF.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 0
  · intro s hs k h
    simp only [F, max_eq_left hs, sub_sub_sub_cancel_right]

omit hconn hC htend [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma tendsto_position_left {s : ℝ} {n : ℕ}
    (hl : (S n).time < s) (hu : s ≤ (S (n+1)).time)
    {F : V → ℝ → ℝ} (hF : ∀ k, Continuous (F k)) :
    Tendsto (fun u ↦ F (X (max u 0)) u) (𝓝[<] s) (𝓝 (F (S n).pos s)) := by
  have h₀ : 0 ≤ (S n).time := monotone_skeleton_time hw hc hχ (Nat.zero_le n)
  refine ((hF (S n).pos).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hl] with u h
  rw [max_eq_left (h₀.trans h.1.le), position_between_jumps hw hc hχ h.1.le (h.2.trans_le hu)]

/-- Proposition 5.1(a), the càdlàg property on the nonnegative half-line. -/
theorem isCadlag_compensatedPhi (i j : V) : IsCadlag (fun t ↦ M i j (max t 0)) := by
  obtain ⟨F, hF, hM, -⟩ := exists_continuous_compensatedPhi hconn hw hc hχ hC htend i j
  constructor
  · intro s
    rcases lt_or_ge s 0 with hs | hs
    · refine continuousWithinAt_const.congr_of_eventuallyEq ?_
        (congrArg (M i j) (max_eq_right hs.le))
      filter_upwards [Ioo_mem_nhdsGT hs] with u hu
      rw [max_eq_right hu.2.le]
    obtain ⟨n, hl, hu⟩ := exists_holding_interval_right rfl htend hs
    refine (hF (S n).pos).continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hu] with u h
      rw [hM, max_eq_left (hs.trans h.1.le), position_between_jumps hw hc hχ (hl.trans h.1.le) h.2]
    · rw [hM, max_eq_left hs, position_between_jumps hw hc hχ hl hu]
  · intro s
    rcases le_or_gt s 0 with hs | hs
    · refine ⟨M i j 0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [max_eq_right ((le_of_lt hu).trans hs)]
    obtain ⟨n, hl, hu⟩ := exists_holding_interval_left rfl htend hs
    exact ⟨_, (tendsto_position_left hw hc hχ hl hu hF).congr'
      (Eventually.of_forall fun u ↦ (hM u).symm)⟩

/-- If the process is at k immediately before s, its jump is the
difference of the two values of φ at the same vector of local times. -/
theorem jumpAt_compensatedPhi_eq (i j : V) {s : ℝ} {n : ℕ}
    (hl : (S n).time < s) (hu : s ≤ (S (n+1)).time) :
    jumpAt (M i j) s = phiAt G (R s) i j (X s) - phiAt G (R s) i j (S n).pos := by
  obtain ⟨F, hF, hM, hsub⟩ := exists_continuous_compensatedPhi hconn hw hc hχ hC htend i j
  have hs : 0 ≤ s := le_trans (monotone_skeleton_time hw hc hχ (Nat.zero_le n)) hl.le
  have hleft := (tendsto_position_left hw hc hχ hl hu hF).congr'
    (Eventually.of_forall fun u ↦ (hM u).symm)
  rw [jumpAt, leftLim_eq_of_tendsto hleft, hM, max_eq_left hs, hsub s hs]

end NonlinearVRJP
