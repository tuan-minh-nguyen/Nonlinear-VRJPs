/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.FluctuationRecovery
public import NonlinearVRJP.Provider.LocalTimeLLN
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A pathwise estimate for the occupation of each vertex

For Lemma 6.1 (`paper/main.tex`, lines 2205–2209), we first bound the deviation
of the rescaled local times from the solution of the ODE by the transformed
fluctuations of lines 2245–2253. Using Lipschitz continuity of the normalized
powers, we then bound the error in the integral equation for each vertex.
-/

public section

open Set MeasureTheory
open scoped NNReal

namespace NonlinearVRJP

variable {V : Type*} [Fintype V] {ϑ : V → ℝ} {α T : ℝ}

private lemma residual_of_distance [Nonempty V] {x y : ℝ → V → ℝ}
    (hy : Provider.IsOdeSolution ϑ α y) (hx : ContinuousOn x (Icc 0 T))
    {K : ℝ≥0} (hK : LipschitzOnWith K (fun z : V → ℝ ↦ fun v ↦ z v ^ α / ∑ j, z j ^ α)
      (Icc ϑ (fun v ↦ ϑ v + T)))
    (hxbox : MapsTo x (Icc 0 T) (Icc ϑ (fun v ↦ ϑ v + T)))
    (hybox : MapsTo y (Icc 0 T) (Icc ϑ (fun v ↦ ϑ v + T)))
    {δ : ℝ} (hδ : 0 ≤ δ) (hxy : ∀ s ∈ Icc 0 T, ‖x s - y s‖ ≤ δ)
    (i : V) (t : ℝ) (ht : t ∈ Icc 0 T) :
    |x t i - ϑ i - ∫ s in (0 : ℝ)..t, x s i ^ α / ∑ j, x s j ^ α| ≤ (1 + K * T) * δ := by
  let F := fun z : V → ℝ ↦ fun v ↦ z v ^ α / ∑ j, z j ^ α
  have hxi : IntervalIntegrable (fun s ↦ F (x s) i) volume 0 t :=
    (((continuous_apply i).comp_continuousOn (hK.continuousOn.comp hx hxbox)).mono
      (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have hyi : IntervalIntegrable (fun s ↦ F (y s) i) volume 0 t :=
    (((continuous_apply i).comp_continuousOn (hK.continuousOn.comp
      (hy.continuousOn.mono Icc_subset_Ici_self) hybox)).mono
      (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have hsol : (∫ s in (0 : ℝ)..t, F (y s) i) = y t i - ϑ i := by
    rw [← hy.1]
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
      ((continuous_apply i).comp_continuousOn (hy.continuousOn.mono Icc_subset_Ici_self)) _ hyi
    exact fun u hu ↦ (hy.hasDerivWithinAt_coord hu.1.le i).mono
      (fun _ h ↦ hu.1.le.trans (le_of_lt h))
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t) (f := fun s ↦ F (y s) i - F (x s) i) (C := K * δ) (by
      rw [uIoc_of_le ht.1]
      intro s hs
      have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      refine (norm_le_pi_norm (F (y s) - F (x s)) i).trans ?_
      rw [← dist_eq_norm, dist_comm]
      refine (hK.dist_le_mul _ (hxbox hs') _ (hybox hs')).trans ?_
      rw [dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (hxy s hs') K.coe_nonneg)
  rw [intervalIntegral.integral_sub hyi hxi, hsol, Real.norm_eq_abs, sub_zero,
    abs_of_nonneg ht.1] at hb
  have hd : |x t i - y t i| ≤ δ := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (x t - y t) i).trans (hxy t ht)
  calc
    _ = |(x t i - y t i) + (y t i - ϑ i - ∫ s in (0 : ℝ)..t, F (x s) i)| := by
      unfold F
      congr 1
      ring
    _ ≤ δ + K * δ * T := (abs_add_le _ _).trans
      (add_le_add hd (hb.trans (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg K.coe_nonneg hδ))))
    _ = _ := by ring

/-- At each scale n, a bound B for the transformed fluctuations controls the error
in the equation for the rescaled local times uniformly up to time T. -/
theorem exists_bound_rescaled_residual [Nontrivial V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hϑ : ∀ v, 0 < ϑ v) (hα : 1 < α) (ρ : V) (hT : 0 < T) :
    ∃ C > (0 : ℝ), ∀ n : ℝ, 0 < n → ∀ χ : G.Dart → ℕ → ℝ, (∀ e k, 0 ≤ χ e k) →
      (∀ e, ¬ BddAbove (range fun m ↦ ∑ k ∈ Finset.range m, χ e k)) →
      ∀ B : ℝ, 0 ≤ B →
      let x : ℝ → V → ℝ := fun t v ↦ localTime (neighborSet_nonempty_of_connected hconn)
        (fun u ↦ u ^ α) (fun j ↦ n * ϑ j) ρ χ v (n * t) / n
      (∀ i, ∀ t ∈ Icc 0 T,
        |fluctuationDifference α (n ^ ((α + 1) / 2)) ρ (x t) ϑ i| ≤ B) →
      ∀ i, ∀ t ∈ Icc 0 T,
        |x t i - ϑ i - ∫ s in (0 : ℝ)..t, x s i ^ α / ∑ v, x s v ^ α| ≤
          C * B / n ^ ((α + 1) / 2) := by
  obtain ⟨D, hD, hd⟩ := exists_bound_scaled_deviation hϑ hα T
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_normalized_rpow hϑ (fun v ↦ ϑ v + T) α
  obtain ⟨y, hy'⟩ := (Provider.ode_wellPosed ϑ hϑ α hα).1
  have hy : Provider.IsOdeSolution ϑ α y := hy'
  have hbox : MapsTo y (Icc 0 T) (Icc ϑ (fun v ↦ ϑ v + T)) := by
    intro s hs
    have hge := hy.ge hϑ s hs.1
    refine ⟨hge, fun i ↦ ?_⟩
    have hi := Finset.single_le_sum (f := fun j ↦ y s j - ϑ j)
      (fun j _ ↦ sub_nonneg.mpr (hge j)) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib, hy.sum_eq hϑ s hs.1, add_sub_cancel_left] at hi
    exact sub_le_iff_le_add'.mp (hi.trans hs.2)
  refine ⟨(1 + K * T) * D, by positivity, ?_⟩
  intro n hn χ hχ hdiv B hB x hZ i t ht
  let r := n ^ ((α + 1) / 2)
  have hr : 0 < r := Real.rpow_pos_of_pos hn _
  have hc : Continuous x := (continuous_rescaled_localTime
    (neighborSet_nonempty_of_connected hconn) hϑ α ρ hn hχ).1
  obtain ⟨-, hx, hsum, -⟩ := Provider.rescaled_path_properties hconn hϑ hα ρ hχ hdiv hn T
  have hxbox : MapsTo x (Icc 0 T) (Icc ϑ (fun v ↦ ϑ v + T)) :=
    fun s hs ↦ ⟨fun v ↦ (hx s hs v).1, fun v ↦ (hx s hs v).2⟩
  have hxy (s : ℝ) (hs : s ∈ Icc 0 T) : ‖x s - y s‖ ≤ D * B / r := by
    have hdiff (v : V) : fluctuationPhi α (y s v) - fluctuationPhi α (y s ρ) =
        fluctuationPhi α (ϑ v) - fluctuationPhi α (ϑ ρ) := by
      unfold fluctuationPhi
      rw [← sub_div, ← sub_div, show 1 - α = -(α - 1) by ring, hy.rpow_sub_rpow hϑ hα ρ v s hs.1]
    have hb : ‖fluctuationDifference α r ρ (x s) ϑ‖ ≤ B := by
      rw [pi_norm_le_iff_of_nonneg hB]
      exact fun v ↦ (Real.norm_eq_abs _).trans_le (hZ v s hs)
    rw [le_div_iff₀ hr, mul_comm]
    exact (hd ρ (x s) (y s) r hr.le (hx s hs)
      (fun v ↦ ⟨(hbox hs).1 v, (hbox hs).2 v⟩)
      ((hsum s hs).trans (hy.sum_eq hϑ s hs.1).symm) hdiff).trans
        (mul_le_mul_of_nonneg_left hb hD.le)
  exact (residual_of_distance hy hc.continuousOn hK hxbox hbox
    (div_nonneg (mul_nonneg hD.le hB) hr.le) hxy i t ht).trans_eq (by unfold r; ring)

end NonlinearVRJP
