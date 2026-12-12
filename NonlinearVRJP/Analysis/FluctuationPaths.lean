/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.FluctuationRecovery
public import NonlinearVRJP.Provider.LocalTimeLLN
import Mathlib.Tactic.Ring

/-!
# Recovery of the fluctuations on the rescaled paths

For Theorem 1.3 (`paper/main.tex`, lines 2245–2253 and 2294–2307), we
prove both Taylor estimates simultaneously for the exponential clock
construction. On bounded sets of the transformed fluctuations we can
control the error directly by the reciprocal of the fluctuation scale.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

variable {V Ω : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [G.LocallyFinite]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α T : ℝ} {ϑ : V → ℝ} {y : ℝ → V → ℝ}

private theorem ode_bounds_and_difference (hϑ : ∀ v, 0 < ϑ v) (hα : 1 < α)
    (hy : Provider.IsOdeSolution ϑ α y) (ρ : V) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∀ i, y t i ∈ Icc (ϑ i) (ϑ i + T)) ∧
      (∀ i, fluctuationPhi α (y t i) - fluctuationPhi α (y t ρ) =
        fluctuationPhi α (ϑ i) - fluctuationPhi α (ϑ ρ)) := by
  constructor
  · intro i
    have hge := hy.ge hϑ t ht.1
    have hi := Finset.single_le_sum (f := fun j ↦ y t j - ϑ j)
      (fun j _ ↦ sub_nonneg.mpr (hge j)) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib, hy.sum_eq hϑ t ht.1, add_sub_cancel_left] at hi
    exact ⟨hge i, sub_le_iff_le_add'.mp (hi.trans ht.2)⟩
  · intro i
    unfold fluctuationPhi
    rw [← sub_div, ← sub_div, show 1 - α = -(α - 1) by ring, hy.rpow_sub_rpow hϑ hα ρ i t ht.1]

variable (hconn : G.Connected) (hϑ : ∀ v, 0 < ϑ v) (hα : 1 < α)
  (hy : Provider.IsOdeSolution ϑ α y) (ρ : V) (χ : ℕ → G.Dart → ℕ → Ω → ℝ)
  (hind : ∀ n, iIndepFun (fun q : G.Dart × ℕ ↦ χ n q.1 q.2) P)
  (hlaw : ∀ n e k, HasLaw (χ n e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "X" => (fun (n : ℕ) ω (t : ℝ) v ↦ localTime g (fun u ↦ u ^ α)
  (fun i ↦ (n : ℝ) * ϑ i) ρ (fun e k ↦ χ n e k ω) v (n * t) / n)

include hϑ hα hy hind hlaw

/-- We can choose the same constant for every n and t on one event of
probability one. Independence between different scales is unnecessary. -/
theorem ae_bound_fluctuation_paths (T : ℝ) :
    ∃ C > (0 : ℝ), ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < n → ∀ t ∈ Icc 0 T,
      let r := (n : ℝ) ^ ((α + 1) / 2)
      let x := X n ω t
      let Z := fluctuationDifference α r ρ x ϑ
      ‖fun i ↦ Z i + r * ((x i - y t i) / y t i ^ α - (x ρ - y t ρ) / y t ρ ^ α)‖ ≤
        C * r * ‖x - y t‖ ^ 2 ∧
      ‖fun i ↦ r * (x i - y t i) + y t i ^ α *
        (Z i - (∑ j, y t j ^ α * Z j) / ∑ j, y t j ^ α)‖ ≤ C * r * ‖x - y t‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_bound_fluctuation_recovery_of_initial hϑ hα T
  refine ⟨C, hC, ?_⟩
  filter_upwards [ae_all_iff.mpr (fun n ↦ ae_clock_regular hconn P (χ n) (hind n) (hlaw n))]
    with ω hω
  intro n hn t ht r x Z
  obtain ⟨-, hx, hs, -⟩ := Provider.rescaled_path_properties hconn hϑ hα ρ (hω n).1
    (hω n).2 (Nat.cast_pos.mpr hn) T
  obtain ⟨hyb, hd⟩ := ode_bounds_and_difference hϑ hα hy ρ ht
  exact hb ρ x (y t) r (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hx t ht) hyb
    ((hs t ht).trans (hy.sum_eq hϑ t ht.1).symm) hd

/-- We bound the scaled deviation and the recovery error directly by
the transformed fluctuations. For bounded Z the second estimate tends
to zero uniformly in t after division by r. -/
theorem ae_fluctuation_recovery_of_transformed (T : ℝ) :
    ∃ D > (0 : ℝ), ∃ B > (0 : ℝ), ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < n → ∀ t ∈ Icc 0 T,
      let r := (n : ℝ) ^ ((α + 1) / 2)
      let x := X n ω t
      let Z := fluctuationDifference α r ρ x ϑ
      r * ‖x - y t‖ ≤ D * ‖Z‖ ∧
      r * ‖fun i ↦ r * (x i - y t i) + y t i ^ α *
        (Z i - (∑ j, y t j ^ α * Z j) / ∑ j, y t j ^ α)‖ ≤ B * ‖Z‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := ae_bound_fluctuation_paths hconn hϑ hα hy ρ χ hind hlaw T
  obtain ⟨D, hD, hd⟩ := exists_bound_scaled_deviation hϑ hα T
  refine ⟨D, hD, C * D ^ 2, by positivity, ?_⟩
  filter_upwards [hb, ae_all_iff.mpr (fun n ↦ ae_clock_regular hconn P (χ n) (hind n) (hlaw n))]
    with ω hω' hω
  intro n hn t ht r x Z
  have hr : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨-, hx, hs, -⟩ := Provider.rescaled_path_properties hconn hϑ hα ρ (hω n).1
    (hω n).2 (Nat.cast_pos.mpr hn) T
  obtain ⟨hyb, hdiff⟩ := ode_bounds_and_difference hϑ hα hy ρ ht
  have h : r * ‖x - y t‖ ≤ D * ‖Z‖ :=
    hd ρ x (y t) r hr (hx t ht) hyb ((hs t ht).trans (hy.sum_eq hϑ t ht.1).symm) hdiff
  refine ⟨h, (mul_le_mul_of_nonneg_left (hω' n hn t ht).2 hr).trans ?_⟩
  calc
    r * (C * r * ‖x - y t‖ ^ 2) = C * (r * ‖x - y t‖) ^ 2 := by ring
    _ ≤ C * (D * ‖Z‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hr (norm_nonneg _)) h 2) hC.le
    _ = _ := by ring

end NonlinearVRJP
