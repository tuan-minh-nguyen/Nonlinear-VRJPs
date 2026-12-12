/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Appendix.SeriesMGF
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# The integral identity for the exponential moment in Lemma B.3

In the notation of `paper/main.tex`, lines 2395–2437, we integrate over the next
arrival time. We first compute the integral over a bounded interval by absolute
continuity. In this argument we only assume that the weight is measurable and
satisfies the lower bound and integrability hypotheses of Lemma B.3.
-/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace NonlinearVRJP

private theorem ac_exp_interval {t T : ℝ} {g : ℝ → ℝ} (hg : AbsolutelyContinuousOnInterval g t T) :
    AbsolutelyContinuousOnInterval (Real.exp ∘ g) t T := by
  obtain ⟨C, hC⟩ := hg.exists_bound
  obtain ⟨K, hK⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith
    (by decide) (convex_Icc (-C) C) isCompact_Icc
  refine hK.comp_absolutelyContinuousOnInterval (fun u hu ↦ ?_) hg
  exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hC u hu)

private theorem lintegral_exp_tail_Ioc {f : ℝ → ℝ} {t T : ℝ}
    (hf : IntegrableOn f (Ioi t)) (hp : ∀ u ∈ Ioi t, 0 ≤ 1 + f u) (ht : t ≤ T) :
    (∫⁻ u in Ioc t T, ENNReal.ofReal ((1 + f u) * Real.exp (∫ x in Ioi u, f x)) *
      ENNReal.ofReal (Real.exp (-(u - t)))) =
    ENNReal.ofReal (Real.exp (∫ x in Ioi t, f x) -
      Real.exp (∫ x in Ioi T, f x) * Real.exp (-(T - t))) := by
  let g := fun u ↦ (∫ x in Ioi t, f x) - ∫ x in t..u, 1 + f x
  have hfi (u : ℝ) (hu : t ≤ u) : IntervalIntegrable f volume t u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mpr (hf.mono_set Ioc_subset_Ioi_self)
  have hi : IntervalIntegrable (fun x ↦ 1 + f x) volume t T :=
    intervalIntegrable_const.add (hfi T ht)
  have hac : AbsolutelyContinuousOnInterval (Real.exp ∘ g) t T :=
    ac_exp_interval (contDiffOn_const.absolutelyContinuousOnInterval.sub
      (hi.absolutelyContinuousOnInterval_intervalIntegral (c := t) (by simp)))
  have hg (u : ℝ) (hu : t ≤ u) :
      (Real.exp ∘ g) u = Real.exp (∫ x in Ioi u, f x) * Real.exp (-(u - t)) := by
    rw [Function.comp_apply, ← Real.exp_add]
    unfold g
    rw [intervalIntegral.integral_add intervalIntegrable_const (hfi u hu),
      intervalIntegral.integral_const, smul_eq_mul, mul_one,
      ← intervalIntegral.integral_Ioi_sub_Ioi hf hu]
    ring_nf
  have hd : ∀ᵐ u ∂volume.restrict (Ioc t T),
      -deriv (Real.exp ∘ g) u =
        (1 + f u) * Real.exp (∫ x in Ioi u, f x) * Real.exp (-(u - t)) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hi.ae_hasDerivAt_integral] with u hdu hu
    have hiu := hdu (by rw [uIcc_of_le ht]; exact Ioc_subset_Icc_self hu) t (by simp)
    have hg' : HasDerivAt g (-(1 + f u)) u := hiu.const_sub _
    rw [show deriv (Real.exp ∘ g) u = (Real.exp ∘ g) u * (-(1 + f u)) from hg'.exp.deriv,
      hg u hu.1.le]
    ring
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc t T)] (fun u ↦ -deriv (Real.exp ∘ g) u) := by
    filter_upwards [hd, ae_restrict_mem measurableSet_Ioc] with u hu hu'
    change 0 ≤ -deriv (Real.exp ∘ g) u
    rw [hu]
    exact mul_nonneg (mul_nonneg (hp u hu'.1) (Real.exp_pos _).le) (Real.exp_pos _).le
  have hint : IntegrableOn (fun u ↦ -deriv (Real.exp ∘ g) u) (Ioc t T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hac.intervalIntegrable_deriv.neg
  calc
    _ = ∫⁻ u in Ioc t T, ENNReal.ofReal (-deriv (Real.exp ∘ g) u) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hd, ae_restrict_mem measurableSet_Ioc] with u hu hu'
      rw [hu, ENNReal.ofReal_mul (mul_nonneg (hp u hu'.1) (Real.exp_pos _).le)]
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
        ← intervalIntegral.integral_of_le ht, intervalIntegral.integral_neg,
        hac.integral_deriv_eq_sub, neg_sub, hg T ht, hg t le_rfl, sub_self, neg_zero,
        Real.exp_zero, mul_one]

private theorem lintegral_exp_tail_Ioi {f : ℝ → ℝ} {t : ℝ}
    (hf : IntegrableOn f (Ioi t)) (hp : ∀ u ∈ Ioi t, 0 ≤ 1 + f u) :
    (∫⁻ u in Ioi t, ENNReal.ofReal ((1 + f u) * Real.exp (∫ x in Ioi u, f x)) *
      ENNReal.ofReal (Real.exp (-(u - t)))) =
    ENNReal.ofReal (Real.exp (∫ x in Ioi t, f x)) := by
  let F := fun u ↦ Real.exp (∫ x in Ioi u, f x)
  let g := fun u ↦ ENNReal.ofReal ((1 + f u) * F u) * ENNReal.ofReal (Real.exp (-(u - t)))
  let S := fun n : ℕ ↦ Ioc t (n : ℝ)
  have hmono : Monotone S := fun _ _ h ↦ Ioc_subset_Ioc le_rfl (Nat.cast_le.mpr h)
  have hS : (⋃ n, S n) = Ioi t := by
    ext u
    rw [mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact hn.1
    · intro hu
      obtain ⟨n, hn⟩ := exists_nat_gt u
      exact ⟨n, hu, hn.le⟩
  have hlim : Tendsto (fun n : ℕ ↦ ∫⁻ u in S n, g u) atTop
      (𝓝 (∫⁻ u in Ioi t, g u)) := by
    rw [← hS, setLIntegral_iUnion_of_directed g hmono.directed_le]
    exact tendsto_atTop_iSup fun _ _ h ↦ lintegral_mono_set (hmono h)
  have hF : Tendsto (fun n : ℕ ↦ F n) atTop (𝓝 1) := by
    simpa only [Real.exp_zero] using!
      (tendsto_integral_Ioi_zero (μ := volume) (f := f) tendsto_natCast_atTop_atTop).rexp
  have he : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) - t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_atTop_add_const_right _ (-t) tendsto_natCast_atTop_atTop))
  have hlim' : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
      (F t - F n * Real.exp (-((n : ℝ) - t)))) atTop (𝓝 (ENNReal.ofReal (F t))) := by
    simpa only [mul_zero, sub_zero] using ENNReal.tendsto_ofReal ((hF.mul he).const_sub (F t))
  apply tendsto_nhds_unique hlim
  refine hlim'.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)] with n hn
  exact (lintegral_exp_tail_Ioc hf hp hn).symm

/-- **Lemma B.3**. We average the moment over the next waiting time after time `t`.
The constant `b` is a positive lower bound for the weight on `[c,∞)`. -/
theorem lintegral_seriesMGF {w : ℝ → ℝ} {c r y b t : ℝ}
    (hr : 0 < r) (hw : Measurable w) (hb : 0 < b) (hy : y < b)
    (hwb : ∀ x ∈ Ici c, b ≤ w x) (hwi : IntegrableOn (fun x ↦ 1 / w x) (Ioi c))
    (ht : 0 ≤ t) :
    (∫⁻ u in Ioi t, ENNReal.ofReal (w (c + r⁻¹ * u) / (w (c + r⁻¹ * u) - y) *
      seriesMGF w c r y u) * ENNReal.ofReal (Real.exp (-(u - t)))) =
    ENNReal.ofReal (seriesMGF w c r y t) := by
  let f := fun u ↦ y / (w (c + r⁻¹ * u) - y)
  have hf : IntegrableOn f (Ioi t) :=
    (integrableOn_seriesMGF_exponent hr hw hb hy hwb hwi).mono_set (Ioi_subset_Ioi ht)
  have hwu (u : ℝ) (hu : u ∈ Ioi t) : b ≤ w (c + r⁻¹ * u) :=
    hwb _ (le_add_of_nonneg_right (mul_nonneg (inv_pos.mpr hr).le (ht.trans (le_of_lt hu))))
  have heq (u : ℝ) (hu : u ∈ Ioi t) :
      w (c + r⁻¹ * u) / (w (c + r⁻¹ * u) - y) = 1 + f u := by
    have hyu := sub_pos.mpr (hy.trans_le (hwu u hu))
    unfold f
    rw [← div_self hyu.ne', ← add_div, sub_add_cancel]
  have hp (u : ℝ) (hu : u ∈ Ioi t) : 0 ≤ 1 + f u := by
    rw [← heq u hu]
    exact div_nonneg (hb.le.trans (hwu u hu)) (sub_nonneg.mpr (hy.le.trans (hwu u hu)))
  refine Eq.trans ?_ (lintegral_exp_tail_Ioi hf hp)
  refine setLIntegral_congr_fun measurableSet_Ioi (fun u hu ↦ ?_)
  rw [heq u hu]
  rfl

end NonlinearVRJP
