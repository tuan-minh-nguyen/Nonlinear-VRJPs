/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Provider.OdeUniqueness
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.Gronwall

/-!
# The deterministic estimate for the law of large numbers

Source: `paper/main.tex`, lines 2202–2203 and 2232–2242.

For a continuous trajectory `x`, write `z(t) = ϑ + ∫₀ᵗ π(x(s)) ds`. We apply Grönwall's
inequality to `z - y`, where `y` solves the limiting ODE. In this way we require only
a uniform bound on `x - z`, with no differentiability assumption on `x`.
-/

public section

noncomputable section

open Set
open scoped NNReal

namespace NonlinearVRJP

variable {V : Type*} [Fintype V] [Nonempty V]

/-- On each closed box with a strictly positive lower bound, the normalized power
field of (gff:ode) is Lipschitz. -/
theorem exists_lipschitzOnWith_normalized_rpow {ϑ : V → ℝ} (hϑ : ∀ v, 0 < ϑ v)
    (b : V → ℝ) (α : ℝ) :
    ∃ K, LipschitzOnWith K (fun x : V → ℝ ↦ fun v ↦ x v ^ α / ∑ u, x u ^ α) (Icc ϑ b) := by
  have hpos (x : V → ℝ) (hx : x ∈ Icc ϑ b) (v : V) : 0 < x v :=
    (hϑ v).trans_le (hx.1 v)
  have hp (v : V) : ContDiffOn ℝ 1 (fun x : V → ℝ ↦ x v ^ α) (Icc ϑ b) :=
    (contDiffOn_apply ℝ (fun _ : V ↦ ℝ) v _).rpow_const_of_ne
      (fun x hx ↦ (hpos x hx v).ne')
  have hs : ContDiffOn ℝ 1 (fun x : V → ℝ ↦ ∑ u, x u ^ α) (Icc ϑ b) :=
    ContDiffOn.sum (f := fun u (x : V → ℝ) ↦ x u ^ α) fun u _ ↦ hp u
  have hd : ContDiffOn ℝ 1 (fun x : V → ℝ ↦ fun v ↦ x v ^ α / ∑ u, x u ^ α) (Icc ϑ b) := by
    refine contDiffOn_pi.mpr fun v ↦ (hp v).div hs fun x hx ↦ ?_
    exact (Finset.sum_pos (fun u _ ↦ Real.rpow_pos_of_pos (hpos x hx u) α)
      Finset.univ_nonempty).ne'
  exact hd.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc

private theorem gronwall_residual (K : ℝ≥0) (t δ : ℝ) :
    δ + gronwallBound 0 K (K * δ) t = Real.exp (K * t) * δ := by
  by_cases hk : (K : ℝ) = 0
  · simp [hk, gronwallBound_K0]
  rw [gronwallBound_of_K_ne_0 hk, mul_div_cancel_left₀ _ hk]
  ring

/-- For fixed `ϑ, α, T` we may choose the same constant for all trajectories and residuals.
The box `ϑ v ≤ x t v ≤ ϑ v + T` contains the region of line 2203 of the paper. -/
theorem exists_bound_of_ode_residual {ϑ : V → ℝ} (hϑ : ∀ v, 0 < ϑ v) (α T : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ → V → ℝ, y 0 = ϑ →
      (∀ t, 0 ≤ t → HasDerivWithinAt y
        (fun v ↦ y t v ^ α / ∑ u, y t u ^ α) (Ici 0) t) →
      ∀ x : ℝ → V → ℝ, ContinuousOn x (Icc 0 T) →
      (∀ t ∈ Icc 0 T, ∀ v, x t v ∈ Icc (ϑ v) (ϑ v + T)) →
      ∀ δ : ℝ, 0 ≤ δ →
      (∀ v, ∀ t ∈ Icc 0 T,
        |x t v - ϑ v - ∫ s in (0 : ℝ)..t, x s v ^ α / ∑ u, x s u ^ α| ≤ δ) →
      ∀ v, ∀ t ∈ Icc 0 T, |x t v - y t v| ≤ C * δ := by
  let b : V → ℝ := fun v ↦ ϑ v + T
  let F : (V → ℝ) → V → ℝ := fun x v ↦ x v ^ α / ∑ u, x u ^ α
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_normalized_rpow hϑ b α
  change LipschitzOnWith K F (Icc ϑ b) at hK
  refine ⟨Real.exp (K * T), Real.exp_pos _, ?_⟩
  intro y hy₀ hy x hx hbox δ hδ herr
  have hsol : Provider.IsOdeSolution ϑ α y := ⟨hy₀, hy⟩
  have hymem (t : ℝ) (ht : t ∈ Icc 0 T) : y t ∈ Icc ϑ b := by
    have hge := hsol.ge hϑ t ht.1
    refine ⟨hge, fun v ↦ ?_⟩
    have hsum : ∑ u, (y t u - ϑ u) = t := by
      rw [Finset.sum_sub_distrib, hsol.sum_eq hϑ t ht.1, add_sub_cancel_left]
    have hle := Finset.single_le_sum (f := fun u ↦ y t u - ϑ u)
      (fun u _ ↦ sub_nonneg.mpr (hge u)) (Finset.mem_univ v)
    rw [hsum] at hle
    exact sub_le_iff_le_add'.mp (hle.trans ht.2)
  have hxmem : MapsTo x (Icc 0 T) (Icc ϑ b) :=
    fun t ht ↦ ⟨fun v ↦ (hbox t ht v).1, fun v ↦ (hbox t ht v).2⟩
  let z : ℝ → V → ℝ := fun t v ↦ ϑ v + ∫ s in (0 : ℝ)..t, F (x s) v
  have hz (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt z (F (x t)) (Icc 0 T) t := by
    refine hasDerivWithinAt_pi.mpr fun v ↦ ?_
    have hc : ContinuousOn (fun s ↦ F (x s) v) (Icc 0 T) :=
      (continuous_apply v).comp_continuousOn (hK.continuousOn.comp hx hxmem)
    have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
    apply HasDerivWithinAt.const_add
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hc.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)
  have hdx (t : ℝ) (ht : t ∈ Icc 0 T) : dist (x t) (z t) ≤ δ := by
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hδ]
    intro v
    rw [Pi.sub_apply, Real.norm_eq_abs]
    simpa only [z, F, sub_add_eq_sub_sub] using herr v t ht
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun s ↦ z s - y s) (F (x t) - F (y t)) (Icc 0 T) t :=
    (hz t ht).sub ((hy t ht.1).mono Icc_subset_Ici_self)
  have hbound (t : ℝ) (ht : t ∈ Ico 0 T) :
      ‖F (x t) - F (y t)‖ ≤ K * ‖z t - y t‖ + K * δ := by
    have ht' := Ico_subset_Icc_self ht
    rw [← dist_eq_norm, ← dist_eq_norm]
    calc
      _ ≤ K * dist (x t) (y t) := hK.dist_le_mul _ (hxmem ht') _ (hymem t ht')
      _ ≤ K * (δ + dist (z t) (y t)) :=
        mul_le_mul_of_nonneg_left ((dist_triangle _ (z t) _).trans
          (add_le_add_left (hdx t ht') _)) K.coe_nonneg
      _ = _ := by ring
  have hz₀ : z 0 = ϑ := by ext v; simp [z]
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun s ↦ z s - y s) (f' := fun s ↦ F (x s) - F (y s)) (δ := 0)
    (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (by simp [hz₀, hy₀]) hbound
  intro v t ht
  have hdist : dist (x t) (y t) ≤ Real.exp (K * T) * δ := by
    rw [← gronwall_residual]
    apply (dist_triangle _ (z t) _).trans
    refine add_le_add (hdx t ht) ?_
    rw [dist_eq_norm]
    exact (hgr t ht).trans (gronwallBound_mono le_rfl
      (mul_nonneg K.coe_nonneg hδ) K.coe_nonneg (by simpa using ht.2))
  rw [dist_eq_norm] at hdist
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using
    (norm_le_pi_norm (x t - y t) v).trans hdist

end NonlinearVRJP
