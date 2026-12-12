/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.DriftVariation
public import NonlinearVRJP.Poisson.TailComparison
import NonlinearVRJP.Poisson.WeightLimit
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp

/-!
# Variation and jump estimates from the same bound

For Propositions 5.5 and 5.7 (`paper/main.tex`, lines 1208–1283 and
1530–1591), we let J bound the absolute size of all future jumps and
bound the absolute drift rate at the current vertex by 4J times the
logarithmic derivative of the weight. We then estimate both quantities
by reciprocal powers of the weight of the total local time.
-/

public section

open Filter MeasureTheory Set Finset Asymptotics

namespace NonlinearVRJP

private lemma drift_rate_le {r s R S d C K : ℝ} {n : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hR : 0 < R) (hRS : R ≤ S)
    (hd : 0 ≤ d) (hK : 0 < K) (hn : 1 ≤ n) (hg : s * R ≤ C * r * S) :
    4 * (K / S ^ n) * (d / s) ≤
      4 * K * C / R ^ n * r * (d / s ^ 2) := by
  have hS := hR.trans_le hRS
  have he : s * R ^ n ≤ C * r * S ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [pow_succ', pow_succ', ← mul_assoc, ← mul_assoc]
    exact mul_le_mul hg (pow_le_pow_left₀ hR.le hRS m) (pow_pos hR m).le
      ((mul_pos hs hR).le.trans hg)
  calc
    _ = 4 * K * d / (s ^ 2 * R ^ n * S ^ n) * (s * R ^ n) := by field_simp
    _ ≤ 4 * K * d / (s ^ 2 * R ^ n * S ^ n) * (C * r * S ^ n) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by field_simp

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {w : ℝ → ℝ} {c : ℝ} {ℓ : V → ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ} {C : V → ℝ} {K : ℝ} {n p : ℕ} {J f : ℝ → ℝ}

local notation "L" => localTime hG w ℓ ρ χ
local notation "X" => position hG w ℓ ρ χ
local notation "A" => (∑ v, ℓ v)
local notation "r" => (fun k t ↦ w (L k t))
local notation "W" => (fun t ↦ w (t + A))

variable (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c))
  (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e k, 0 ≤ χ e k)
  (hC : ContDiffOn ℝ 1 w (Ici c))
  (htend : Tendsto (fun m ↦ (skeleton hG w ℓ ρ χ m).time) atTop atTop)

include hw hm hc hχ hC htend

/-- The variation has order at most the reciprocal n-th power of the
weight of the total local time. We take n = 2 at distance one and n = 1
at distance two. -/
theorem eventually_eVariationOn_integral_le (hCp : ∀ k, 0 < C k)
    (hg : ∀ᶠ t in atTop, ∀ u, t ≤ u → ∀ k, r k u * W t ≤ C k * r k t * W u)
    (hK : 0 < K) (hn : 1 ≤ n) (hJ : ∀ᶠ u in atTop, |J u| ≤ K / W u ^ n)
    (hf : ∀ s, 0 ≤ s → IntervalIntegrable f volume 0 s)
    (hd : ∀ u, 0 ≤ u → |f u| ≤ 4 * J u *
      (derivWithin w (Ici c) (L (X u) u) / r (X u) u)) :
    ∀ᶠ t in atTop, eVariationOn (fun s ↦ ∫ u in (0 : ℝ)..s, f u) (Ioi t) ≤
      ENNReal.ofReal ((∑ k, 4 * K * C k) / W t ^ n) := by
  have hshift : Tendsto (fun t : ℝ ↦ t + A) atTop atTop :=
    tendsto_atTop_add_const_right atTop A tendsto_id
  have hr (k) (u) (hu : 0 ≤ u) : 0 < r k u :=
    hw _ ((hc k).trans (localTime_mem_Icc hw hc hχ k hu).1)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hJ
  filter_upwards [hg, eventually_ge_atTop T, eventually_ge_atTop 0,
    hshift.eventually (eventually_ge_atTop c)] with t hgt htT ht hct
  have hW : 0 < W t := hw _ hct
  let B := fun k ↦ 4 * K * C k / W t ^ n * r k t
  have hB (k : V) : 0 ≤ B k := by
    unfold B
    have := hCp k
    have := hr k t ht
    positivity
  refine le_trans (eVariationOn_le_of_occupation hw hC hc hχ htend ht hf B hB ?_) ?_
  · intro u hu
    have hu' := ht.trans hu
    have hdu : 0 ≤ derivWithin w (Ici c) (L (X u) u) := hm.derivWithin_nonneg
    have hru := hr (X u) u hu'
    have hwu : W t ≤ W u := hm hct (hct.trans (add_le_add_left hu _)) (add_le_add_left hu _)
    refine (hd u hu').trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hT u (htT.trans hu))) (by norm_num))
      (div_nonneg hdu hru.le)).trans ?_)
    exact drift_rate_le (hr _ t ht) hru hW hwu hdu hK hn (hgt u hu _)
  · apply ENNReal.ofReal_le_ofReal
    rw [Finset.sum_div]
    exact sum_le_sum fun i _ ↦ (mul_inv_cancel_right₀ (hr i t ht).ne' _).le

omit hc hχ htend hC in
private theorem sq_le_weight_pow {a : ℝ}
    (hint : IntegrableOn (fun u ↦ (w u)⁻¹) (Ici c))
    (hp : p ≤ n * 2)
    (h : ∀ᶠ t in atTop, |f t| ≤ K / w (t + a) ^ n) :
    ∀ᶠ t in atTop, f t ^ 2 ≤ K ^ 2 / w (t + a) ^ p := by
  have hs : Tendsto (fun t : ℝ ↦ t + a) atTop atTop :=
    tendsto_atTop_add_const_right atTop a tendsto_id
  filter_upwards [h, ((tendsto_weight_atTop hw hm hint).comp hs).eventually
    (eventually_ge_atTop 1)] with t ht hw'
  have hwt : 1 ≤ w (t + a) := hw'
  have hsq := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs, div_pow, ← pow_mul] at hsq
  exact hsq.trans (div_le_div_of_nonneg_left (sq_nonneg _)
    (pow_pos (zero_lt_one.trans_le hwt) _) (pow_le_pow_right₀ hwt hp))

/-- We prove finiteness before passing from extended variation to real
variation. The last two conclusions are the smallness estimates for
conditions (iv) and (v) of Proposition 4.1. -/
theorem variation_and_jump_estimates
    (hint : IntegrableOn (fun u ↦ (w u)⁻¹) (Ici c))
    (hlower : ∀ q > 0, ∃ ε > 0, ∀ᶠ t in atTop, ε ≤ w (q * t) / w t)
    (hCp : ∀ k, 0 < C k)
    (hg : ∀ᶠ t in atTop, ∀ u, t ≤ u → ∀ k, r k u * W t ≤ C k * r k t * W u)
    (hK : 0 < K) (hn : 1 ≤ n) (hp : 1 ≤ p) (hpn : p ≤ n * 2)
    (hJ : ∀ᶠ u in atTop, |J u| ≤ K / W u ^ n)
    (hf : ∀ s, 0 ≤ s → IntervalIntegrable f volume 0 s)
    (hd : ∀ u, 0 ≤ u → |f u| ≤ 4 * J u *
      (derivWithin w (Ici c) (L (X u) u) / r (X u) u)) :
    let F := fun s ↦ ∫ u in (0 : ℝ)..s, f u
    (∀ᶠ t in atTop, BoundedVariationOn F (Ioi t)) ∧
    (fun t ↦ (eVariationOn F (Ioi t)).toReal) =o[atTop]
      (fun t ↦ Real.sqrt (reciprocalTail w p (t + A))) ∧
    (fun t ↦ J t ^ 2) =o[atTop] (fun t ↦ reciprocalTail w p (t + A)) := by
  intro F
  have : Nonempty V := ⟨ρ⟩
  have hB : 0 < ∑ k, 4 * K * C k :=
    sum_pos (fun k _ ↦ mul_pos (by positivity) (hCp k)) Finset.univ_nonempty
  have hvar := eventually_eVariationOn_integral_le hw hm hc hχ hC htend hCp hg hK hn hJ hf hd
  refine ⟨hvar.mono fun t h ↦ ne_of_lt (lt_of_le_of_lt h ENNReal.ofReal_lt_top),
    isLittleO_sqrt_reciprocalTail_of_sq_le hw hm hC.continuousOn hint hlower hp (pow_pos hB 2)
      (sq_le_weight_pow (K := ∑ k, 4 * K * C k) hw hm hint hpn ?_),
    isLittleO_reciprocalTail_of_le hw hm hC.continuousOn hint hlower hp (pow_pos hK 2) ?_⟩
  · filter_upwards [hvar, eventually_ge_atTop (c - A)] with t ht ht'
    have hwt : 0 < W t := hw _ (sub_le_iff_le_add.mp ht')
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_le_toReal (ne_of_lt (lt_of_le_of_lt ht ENNReal.ofReal_lt_top))
      ENNReal.ofReal_ne_top).mpr ht |>.trans_eq (ENNReal.toReal_ofReal
        (div_pos hB (pow_pos hwt n)).le)
  · filter_upwards [sq_le_weight_pow hw hm hint hpn hJ] with t ht
    rwa [abs_of_nonneg (sq_nonneg (J t))]

end NonlinearVRJP
