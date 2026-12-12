/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.ObservedPair
import NonlinearVRJP.Construction.SignedCompensation

/-!
# The compensated increment for each directed edge

For Proposition 5.1(a) (`paper/main.tex`, lines 882–924), we test the
increment on (s,t] against an event A observed by s. Whenever this
increment is nonzero, the next jump occurs strictly after s, so we can
read A from the history at the start of the holding interval.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace NonlinearVRJP

open SimpleGraph

variable {Ω V : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Nontrivial V] [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [G.LocallyFinite] [DecidableRel G.Adj]
  {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t)
  (hm : MonotoneOn w (Ici c)) (hc : ∀ v, c ≤ ℓ v) (hC : ContDiffOn ℝ 1 w (Ici c))
  (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "Y" => (fun ω e k ↦ χ e k ω)
local notation "S" => (fun ω ↦ skeleton g w ℓ ρ (Y ω))
local notation "X" => (fun ω ↦ position g w ℓ ρ (Y ω))
local notation "H" => (fun ω ↦ jumpHistory g w ℓ ρ (Y ω))
local notation "J" => (fun ω ↦ pairJump g c w ℓ ρ (Y ω))

include hw hm hc hC hind hlaw

/-- The jump to a prescribed neighbour minus the corresponding rate
integral has mean zero on each event in the past. -/
theorem integral_pairJump_on_edge (i j : V) (sq : Bool) (n : ℕ)
    (k : V) (a : G.neighborSet k) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.comap
      (fun ω (u : Icc (0 : ℝ) s) ↦ X ω u.val) inferInstance] A) :
    let D := A.indicator (fun ω ↦ if (S ω n).pos = k then
      (if (S ω (n+1)).pos = a.val ∧ s < (S ω (n+1)).time ∧ (S ω (n+1)).time ≤ t
        then J ω i j sq k a.val (S ω (n+1)).time else 0) -
      (∫ u in Ioc s t, if (S ω n).time ≤ u ∧ u < (S ω (n+1)).time then
        J ω i j sq k a.val u * w ((S ω n).localTime a.val) else 0)
      else 0)
    Integrable D P ∧ (∫ ω, D ω ∂P) = 0 := by
  classical
  intro D
  obtain ⟨F, hF, hval⟩ := exists_pairJump_history hconn hw hm hc hC ρ χ hind hlaw i j sq k a n
  obtain ⟨B, hB, he⟩ := exists_jumpHistory_event_before hconn hw hc ρ χ hind hlaw n s hA
  let f := (B ×ˢ Ioc s t).indicator F
  have hf : Measurable f := hF.indicator (hB.prod measurableSet_Ioc)
  obtain ⟨C, hC', hbound⟩ := exists_bound_pairJump hconn hw hc hC ρ χ hind hlaw
    i j sq (hs.trans hst)
  have hn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ q ↦ q.1
  have htime : ∀ᵐ ω ∂P, (S ω n).time ≤ (S ω (n+1)).time :=
    hn.mono fun _ hω ↦ monotone_skeleton_time hw hc hω n.le_succ
  have hb : ∀ᵐ ω ∂P, |f (H ω n, (S ω (n+1)).time)| ≤ C := by
    filter_upwards [hval, hbound, htime] with ω hv hω hτ
    unfold f
    by_cases h : (H ω n, (S ω (n+1)).time) ∈ B ×ˢ Ioc s t
    · rw [indicator_of_mem h, hv _ ⟨hτ, le_rfl⟩]
      exact hω k a _ ⟨hs.trans h.2.1.le, h.2.2⟩
    · rw [indicator_of_notMem h, abs_zero]
      exact hC'
  let Y' := fun ω ↦
    (if (S ω n).pos = k ∧ (S ω (n+1)).pos = a.val then f (H ω n, (S ω (n+1)).time) else 0) -
    ∫ u : ℝ, if (S ω n).pos = k ∧ (S ω n).time ≤ u ∧ u < (S ω (n+1)).time
      then f (H ω n, u) * w ((S ω n).localTime a) else 0
  have hy : Integrable Y' P ∧ (∫ ω, Y' ω ∂P) = 0 :=
    integral_jump_compensation hconn hw hm hc ρ χ hind hlaw n k a hf hC' hb
  suffices h : D =ᵐ[P] Y' from ⟨hy.1.congr h.symm, (integral_congr_ae h).trans hy.2⟩
  filter_upwards [hval, he, htime] with ω hv heω hτ
  have hv' (u : ℝ) (hl : (S ω n).time ≤ u) (hu : u ≤ (S ω (n+1)).time) :
      f (H ω n, u) = if ω ∈ A ∧ s < u ∧ u ≤ t then J ω i j sq k a u else 0 := by
    by_cases hsu : s < u
    · simp only [f, Set.indicator, Set.mem_prod, mem_Ioc, hv u ⟨hl, hu⟩,
        ← heω (hsu.trans_le hu)]
    · simp [f, hsu]
  have hInt :
      (∫ u : ℝ, if (S ω n).pos = k ∧ (S ω n).time ≤ u ∧ u < (S ω (n+1)).time
        then f (H ω n, u) * w ((S ω n).localTime a) else 0) =
      if ω ∈ A ∧ (S ω n).pos = k then
        (∫ u in Ioc s t, if (S ω n).time ≤ u ∧ u < (S ω (n+1)).time then
          J ω i j sq k a u * w ((S ω n).localTime a) else 0) else 0 := by
    rw [← integral_indicator measurableSet_Ioc]
    split
    · rename_i h
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      simp only [Set.indicator, mem_Ioc, h.2, true_and]
      by_cases hu : (S ω n).time ≤ u ∧ u < (S ω (n+1)).time
      · rw [ite_eq_left hu, hv' u hu.1 hu.2.le]
        simp [h.1, hu, ite_mul]
      · simp [ite_eq_right hu]
    · rename_i h
      refine integral_eq_zero_of_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only [Pi.zero_apply]
      split
      · rename_i h'
        rw [hv' u h'.2.1 h'.2.2.le, ite_eq_right (fun h'' ↦ h ⟨h''.1, h'.1⟩), zero_mul]
      · rfl
  unfold D Y'
  rw [hInt, hv' _ hτ le_rfl]
  simp only [Set.indicator]
  by_cases ha : ω ∈ A <;> by_cases hk : (S ω n).pos = k <;>
    simp [ha, hk, ite_and]

end NonlinearVRJP
