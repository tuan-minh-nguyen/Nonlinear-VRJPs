/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Limit.ContinuousPaths
public import NonlinearVRJP.Limit.MartingaleModulus
import NonlinearVRJP.Analysis.FluctuationIncrements
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# Uniform control of the oscillations of the transformed fluctuations

In the tightness argument in `paper/main.tex`, lines 2289–2292, we first
estimate the oscillations of a single martingale. For large n we transfer
this estimate using the uniform martingale approximation. For each of
the remaining scales we use the Lipschitz bound for the transformed walk.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma uniform_modulus_of_approximation {T : ℝ≥0}
    {M : ℕ → ℝ≥0 → Ω → ℝ} {U : ℕ → Ω → Icc (0 : ℝ) (T : ℝ) → ℝ}
    {b L : ℕ → ℝ} {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hb : Tendsto b atTop (𝓝 0)) (hL : ∀ n, 0 ≤ L n)
    (he : ∀ᵐ ω ∂P, ∀ n t, |U n ω t - M n ⟨t, t.2.1⟩ ω| ≤ b n)
    (hl : ∀ᵐ ω ∂P, ∀ n s t, s ≤ t → |U n ω t - U n ω s| ≤ L n * ((t : ℝ) - s))
    (hm : ∃ d : ℝ≥0, 0 < d ∧ ∀ᶠ n in atTop,
      P.real {ω | ∃ s t : ℝ≥0, s ≤ t ∧ t ≤ T ∧ (t : ℝ) - s ≤ d ∧
        ε / 2 < |M n t ω - M n s ω|} ≤ η) :
    ∃ d > (0 : ℝ), ∀ n, P.real {ω | ∃ s t, dist s t ≤ d ∧ ε < |U n ω t - U n ω s|} ≤ η := by
  obtain ⟨δ, hδ, hm⟩ := hm
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hm.and (hb.eventually
    (gt_mem_nhds (by positivity : 0 < ε / 4))))
  let B := 1 + ∑ k ∈ Finset.range N, L k
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun k _ ↦ hL k)
  let d := min (δ : ℝ) (ε / B)
  refine ⟨d, lt_min (show 0 < (δ : ℝ) from hδ) (div_pos hε hB), fun n ↦ ?_⟩
  let A := {ω | ∃ s t : ℝ≥0, s ≤ t ∧ t ≤ T ∧ (t : ℝ) - s ≤ δ ∧
    ε / 2 < |M n t ω - M n s ω|}
  have hA : P.real (if N ≤ n then A else ∅) ≤ η := by
    split
    · exact (hN n ‹N ≤ n›).1
    · simpa using hη.le
  refine le_trans (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)) hA
  filter_upwards [he, hl] with ω h h'
  rintro ⟨s, t, hd, hst⟩
  suffices ∀ s t : Icc (0 : ℝ) (T : ℝ), s ≤ t → (t : ℝ) - s ≤ d →
      ε < |U n ω t - U n ω s| → ω ∈ (if N ≤ n then A else ∅) by
    rw [Subtype.dist_eq, Real.dist_eq] at hd
    rcases le_total s t with hle | hle
    · exact this s t hle ((le_abs_self _).trans (by rwa [abs_sub_comm])) hst
    · exact this t s hle ((le_abs_self _).trans hd) (by rwa [abs_sub_comm])
  intro u v huv huv' hlarge
  split
  · rename_i hn
    refine ⟨⟨u, u.2.1⟩, ⟨v, v.2.1⟩, huv, v.2.2, huv'.trans (min_le_left _ _), ?_⟩
    have hb' := (hN n hn).2
    have hv := h n v
    have hu := h n u
    change ε / 2 < |M n ⟨v, v.2.1⟩ ω - M n ⟨u, u.2.1⟩ ω|
    rcases lt_abs.mp hlarge with ha | ha
    · exact lt_abs.mpr (.inl (by linarith [(abs_le.mp hv).2, (abs_le.mp hu).1]))
    · exact lt_abs.mpr (.inr (by linarith [(abs_le.mp hv).1, (abs_le.mp hu).2]))
  · rename_i hn
    have hle : L n ≤ B := le_trans (Finset.single_le_sum (f := L) (fun i _ ↦ hL i)
      (Finset.mem_range.mpr (lt_of_not_ge hn))) (le_add_of_nonneg_left zero_le_one)
    exact (hlarge.not_ge ((h' n u v huv).trans ((mul_le_mul_of_nonneg_right hle
      (sub_nonneg.mpr huv)).trans ((le_div_iff₀' hB).mp
        (huv'.trans (min_le_right _ _)))))).elim

variable {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
  {G : SimpleGraph V} [G.LocallyFinite] [DecidableRel G.Adj]
  [P.IsComplete]
  {α : ℝ} {ϑ : V → ℝ}

/-- The probability bound is uniform over all the positive integer scales.
We work with a version of Z having continuous sample paths. -/
theorem exists_fluctuation_modulus (hconn : G.Connected) (hϑ : ∀ v, 0 < ϑ v)
    (hα : 1 < α) (ρ : V) {y : ℝ → V → ℝ} (hy : Provider.IsOdeSolution ϑ α y)
    (χ : ℕ → G.Dart → ℕ → Ω → ℝ)
    (hind : ∀ n, iIndepFun (fun q : G.Dart × ℕ ↦ χ n q.1 q.2) P)
    (hlaw : ∀ n e k, HasLaw (χ n e k) (expMeasure 1) P)
    {T : ℝ≥0} (hT : 0 < T) {U : ℕ → Ω → C(Icc (0 : ℝ) (T : ℝ), V → ℝ)} :
    let g := neighborSet_nonempty_of_connected hconn
    let N := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)
    let r := fun n ↦ N n ^ ((α + 1) / 2)
    let x := fun n ω (t : ℝ) v ↦ localTime g (fun u ↦ u ^ α) (fun j ↦ N n * ϑ j)
      ρ (fun e k ↦ χ (n+1) e k ω) v (N n * t) / N n
    let Z := fun n ω t ↦ fluctuationDifference α (r n) ρ (x n ω t) ϑ
    (∀ᵐ ω ∂P, ∀ n t, U n ω t = Z n ω t) →
    ∀ i, ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∃ d > (0 : ℝ), ∀ n,
      P.real {ω | ∃ s t, dist s t ≤ d ∧ ε < |U n ω t i - U n ω s i|} ≤ η := by
  intro g N r x Z hu i ε hε η hη
  obtain ⟨𝒢, M, H, hm, hh, ⟨C, -, he⟩, ⟨K, hK, hb⟩, -⟩ :=
    exists_martingales_tendsto_covariation hconn hϑ hα ρ hy χ hind hlaw
      (show 0 < (T : ℝ) from hT)
  have hn (n : ℕ) : 0 < N n := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hr (n : ℕ) : 0 < r n := Real.rpow_pos_of_pos (hn n) _
  have hr' : Tendsto r atTop atTop :=
    (tendsto_rpow_atTop (half_pos (add_pos (zero_lt_one.trans hα) zero_lt_one))).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  obtain ⟨L, hL, hl⟩ := exists_fluctuation_increment_bounds hconn hϑ hα ρ
    (show 0 < (T : ℝ) from hT)
  refine uniform_modulus_of_approximation (U := fun n ω t ↦ U n ω t i)
    (M := fun n ↦ M n i) (T := T) hε hη (tendsto_const_nhds.div_atTop (a := C) hr')
    (fun n ↦ mul_nonneg hL (hr n).le) ?_ ?_ ?_
  · filter_upwards [hu, he] with ω h h'
    intro n t
    rw [h n t]
    exact (h' n i ⟨t, t.2.1⟩ t.2.2).1
  · filter_upwards [hu, ae_all_iff.mpr fun n ↦
      ae_clock_regular hconn P (χ n) (hind n) (hlaw n)] with ω h h'
    intro n s t hst
    rw [h n s, h n t]
    exact (hl _ (h' (n+1)).1 (h' (n+1)).2 _ (hn n) i i s t s.2.1 hst t.2.2).2
  · refine exists_martingale_modulus (A := fun n ↦ H n i i) hT
      (fun n ↦ (hm n i).1) (fun n ↦ ?_) (fun n ↦ ?_)
      (fun n ↦ (hm n i).2.2.mono fun _ h ↦ h.2) hK hr hr'
      (fun n ↦ hb.mono fun _ h ↦ (h n i i).2) (half_pos hε) hη
    · simpa only [sq] using (hh n i i).2.2
    · filter_upwards [(hm n i).2.2, hb] with ω hw hw'
      exact ⟨hw.1, (hw' n i i).1⟩

end NonlinearVRJP
