/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Recovery of local time fluctuations

In `paper/main.tex`, lines 2245–2251 and 2294–2307, we recover the fluctuations
from differences of the function Φ at each vertex and a fixed vertex ρ.
We bound the Taylor remainder using the Lipschitz continuity of the derivative.
We then subtract the weighted average and apply conservation of total local time.
-/

public section

open Set
open scoped NNReal

namespace NonlinearVRJP

noncomputable section

variable {α a : ℝ}

/-- The function Φ from line 2245, evaluated at a positive local time. -/
@[expose] def fluctuationPhi (α x : ℝ) : ℝ := x ^ (1 - α) / (α - 1)

/-- At a positive local time the derivative of Φ is minus the reciprocal weight. -/
theorem hasDerivAt_fluctuationPhi (hα : 1 < α) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fluctuationPhi α) (-(t ^ (-α))) t := by
  have h := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl ht.ne')).div_const (α - 1)
  rw [show 1 - α - 1 = -α by ring,
    show (1 - α) * t ^ (-α) / (α - 1) = -(t ^ (-α)) by
      rw [div_eq_iff (sub_pos.mpr hα).ne']
      ring] at h
  exact h

/-- We can choose the same quadratic remainder constant for all pairs in
a fixed closed interval bounded away from zero. -/
theorem exists_bound_fluctuationPhi (hα : 1 < α) (ha : 0 < a) (b : ℝ) :
    ∃ K ≥ (0 : ℝ), ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |fluctuationPhi α x - fluctuationPhi α y + (x - y) / y ^ α| ≤ K * |x - y| ^ 2 := by
  have hpos (t : ℝ) (ht : t ∈ Icc a b) := ha.trans_le ht.1
  have hc : ContDiffOn ℝ 1 (fun t : ℝ ↦ t ^ (-α)) (Icc a b) :=
    contDiffOn_id.rpow_const_of_ne (fun t ht ↦ (hpos t ht).ne')
  obtain ⟨K, hK⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨K, K.coe_nonneg, fun x hx y hy ↦ ?_⟩
  let f (t : ℝ) := fluctuationPhi α t + t * y ^ (-α)
  let g (t : ℝ) := -(t ^ (-α)) + y ^ (-α)
  have hs : uIcc y x ⊆ Icc a b := uIcc_subset_Icc hy hx
  have hd (t : ℝ) (ht : t ∈ uIcc y x) : HasDerivWithinAt f (g t) (uIcc y x) t := by
    have hi := (hasDerivAt_id' t).mul_const (y ^ (-α))
    rw [one_mul] at hi
    exact ((hasDerivAt_fluctuationPhi hα (hpos t (hs ht))).add hi).hasDerivWithinAt
  have hg (t : ℝ) (ht : t ∈ uIcc y x) : ‖g t‖ ≤ K * |x - y| := by
    rw [show g t = y ^ (-α) - t ^ (-α) by unfold g; ring, ← dist_eq_norm]
    refine (hK.dist_le_mul _ hy _ (hs ht)).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    rw [dist_comm, Real.dist_eq]
    exact abs_sub_left_of_mem_uIcc ht
  have h := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd hg
    left_mem_uIcc right_mem_uIcc
  have he : f x - f y = fluctuationPhi α x - fluctuationPhi α y + (x - y) / y ^ α := by
    unfold f
    rw [Real.rpow_neg (hpos y hy).le, div_eq_mul_inv]
    ring
  rw [he, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← sq] at h
  exact h

variable {V : Type*} [Fintype V]

private lemma centered_error_le {w Z d : V → ℝ} {r D c : ℝ}
    (hw : ∀ i, 0 < w i) (hd : ∑ i, d i = 0)
    (he : ∀ i, |Z i + r * (d i / w i) - c| ≤ D) (i : V) :
    |r * d i + w i * (Z i - (∑ j, w j * Z j) / ∑ j, w j)| ≤ w i * (D + D) := by
  let : Nonempty V := ⟨i⟩
  let e (j : V) := Z j + r * (d j / w j) - c
  have hs : 0 < ∑ j, w j := Finset.sum_pos (fun j _ ↦ hw j) Finset.univ_nonempty
  have hwe (j : V) : w j * e j = w j * Z j + r * d j - c * w j := by
    unfold e
    have := (hw j).ne'
    field_simp
  have hsum : ∑ j, w j * e j = (∑ j, w j * Z j) - c * ∑ j, w j := by
    simp_rw [hwe]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hd, mul_zero,
      add_zero, ← Finset.mul_sum]
  have hmean : |(∑ j, w j * Z j) / (∑ j, w j) - c| ≤ D := by
    rw [div_sub' hs.ne', mul_comm (∑ j, w j) c, abs_div, abs_of_pos hs, div_le_iff₀ hs,
      ← hsum, mul_comm, Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [abs_mul, abs_of_pos (hw j)]
    exact mul_le_mul_of_nonneg_left (he j) (hw j).le
  have hf (m : ℝ) : r * d i + w i * (Z i - m) = w i * (e i - (m - c)) := by
    rw [mul_sub, mul_sub, hwe]
    ring
  rw [hf, abs_mul, abs_of_pos (hw i)]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (he i) hmean)) (hw i).le

/-- The scaled difference relative to vertex ρ. At each time we substitute
the conserved difference along the ODE for the initial difference in line 2251. -/
@[expose] def fluctuationDifference (α r : ℝ) (ρ : V) (x y : V → ℝ) (i : V) : ℝ :=
  r * (fluctuationPhi α (x i) - fluctuationPhi α (x ρ) -
    fluctuationPhi α (y i) + fluctuationPhi α (y ρ))

/-- Uniform Taylor and recovery estimates from lines 2294–2306. The norm on
vectors is the maximum absolute value over the vertices. We allow any
nonnegative scale r, in particular the scale in line 2251. -/
theorem exists_bound_fluctuation_recovery (hα : 1 < α) (ha : 0 < a) (b : ℝ) :
    ∃ C > (0 : ℝ), ∀ (ρ : V) (x y : V → ℝ) (r : ℝ), 0 ≤ r →
      (∀ i, x i ∈ Icc a b) → (∀ i, y i ∈ Icc a b) → (∑ i, x i) = (∑ i, y i) →
      let Z := fluctuationDifference α r ρ x y
      ‖fun i ↦ Z i + r * ((x i - y i) / y i ^ α - (x ρ - y ρ) / y ρ ^ α)‖ ≤
        C * r * ‖x - y‖ ^ 2 ∧
      ‖fun i ↦ r * (x i - y i) + y i ^ α *
        (Z i - (∑ j, y j ^ α * Z j) / ∑ j, y j ^ α)‖ ≤ C * r * ‖x - y‖ ^ 2 := by
  obtain ⟨K, hK, hTaylor⟩ := exists_bound_fluctuationPhi hα ha b
  let C := 1 + 2 * K + 4 * |b ^ α| * K
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro ρ x y r hr hx hy hsum Z
  let R (i : V) := fluctuationPhi α (x i) - fluctuationPhi α (y i) + (x i - y i) / y i ^ α
  have hR (i : V) : |R i| ≤ K * ‖x - y‖ ^ 2 := by
    have hi := norm_le_pi_norm (x - y) i
    rw [Pi.sub_apply, Real.norm_eq_abs] at hi
    exact (hTaylor _ (hx i) _ (hy i)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hi 2) hK)
  let D := 2 * K * r * ‖x - y‖ ^ 2
  have hd : 0 ≤ D := by unfold D; positivity
  have he (i : V) :
      |Z i + r * ((x i - y i) / y i ^ α - (x ρ - y ρ) / y ρ ^ α)| ≤ D := by
    calc
      _ = |r * (R i - R ρ)| := by
        congr 1
        unfold Z fluctuationDifference R
        ring
      _ = r * |R i - R ρ| := by rw [abs_mul, abs_of_nonneg hr]
      _ ≤ r * (K * ‖x - y‖ ^ 2 + K * ‖x - y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hR i) (hR ρ))) hr
      _ = D := by unfold D; ring
  have hbound : 0 ≤ C * r * ‖x - y‖ ^ 2 := by positivity
  constructor
  · rw [pi_norm_le_iff_of_nonneg hbound]
    intro i
    rw [Real.norm_eq_abs]
    apply (he i).trans
    have hk : 2 * K ≤ C :=
      (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hr) (sq_nonneg _)
  · have hp (i : V) := ha.trans_le (hy i).1
    have hw (i : V) := Real.rpow_pos_of_pos (hp i) α
    have hsum' : ∑ i, (x i - y i) = 0 := by rw [Finset.sum_sub_distrib, hsum, sub_self]
    have he' (i : V) := he i
    simp_rw [mul_sub r, ← add_sub_assoc] at he'
    rw [pi_norm_le_iff_of_nonneg hbound]
    intro i
    rw [Real.norm_eq_abs]
    apply (centered_error_le hw hsum' he' i).trans
    have hb : y i ^ α ≤ |b ^ α| :=
      (Real.rpow_le_rpow (hp i).le (hy i).2 (zero_le_one.trans hα.le)).trans (le_abs_self _)
    calc
      _ ≤ |b ^ α| * (D + D) := mul_le_mul_of_nonneg_right hb (add_nonneg hd hd)
      _ = 4 * |b ^ α| * K * r * ‖x - y‖ ^ 2 := by unfold D; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show 4 * |b ^ α| * K ≤ C from le_add_of_nonneg_left (by positivity)) hr) (sq_nonneg _)

/-- Using the bounds at each vertex in line 2295 and the conserved differences
of line 2249, we recover precisely the centring by the initial values ϑ
in line 2251. The constant depends only on ϑ, the horizon T and α. -/
theorem exists_bound_fluctuation_recovery_of_initial [Nonempty V]
    {ϑ : V → ℝ} (hϑ : ∀ i, 0 < ϑ i) (hα : 1 < α) (T : ℝ) :
    ∃ C > (0 : ℝ), ∀ (ρ : V) (x y : V → ℝ) (r : ℝ), 0 ≤ r →
      (∀ i, x i ∈ Icc (ϑ i) (ϑ i + T)) → (∀ i, y i ∈ Icc (ϑ i) (ϑ i + T)) →
      (∑ i, x i) = (∑ i, y i) →
      (∀ i, fluctuationPhi α (y i) - fluctuationPhi α (y ρ) =
        fluctuationPhi α (ϑ i) - fluctuationPhi α (ϑ ρ)) →
      let Z := fluctuationDifference α r ρ x ϑ
      ‖fun i ↦ Z i + r * ((x i - y i) / y i ^ α - (x ρ - y ρ) / y ρ ^ α)‖ ≤
        C * r * ‖x - y‖ ^ 2 ∧
      ‖fun i ↦ r * (x i - y i) + y i ^ α *
        (Z i - (∑ j, y j ^ α * Z j) / ∑ j, y j ^ α)‖ ≤ C * r * ‖x - y‖ ^ 2 := by
  obtain ⟨p, _, hp⟩ := Finset.univ.exists_min_image ϑ Finset.univ_nonempty
  obtain ⟨q, _, hq⟩ := Finset.univ.exists_max_image ϑ Finset.univ_nonempty
  obtain ⟨C, hC, hbound⟩ :=
    exists_bound_fluctuation_recovery (V := V) hα (hϑ p) (ϑ q + T)
  refine ⟨C, hC, ?_⟩
  intro ρ x y r hr hx hy hsum hdiff
  have hbox (i : V) : Icc (ϑ i) (ϑ i + T) ⊆ Icc (ϑ p) (ϑ q + T) :=
    Icc_subset_Icc (hp i (Finset.mem_univ i))
      (add_le_add_left (hq i (Finset.mem_univ i)) T)
  have he : fluctuationDifference α r ρ x y = fluctuationDifference α r ρ x ϑ := by
    funext i
    unfold fluctuationDifference
    congr 1
    linarith only [hdiff i]
  simpa only [he] using hbound ρ x y r hr
    (fun i ↦ hbox i (hx i)) (fun i ↦ hbox i (hy i)) hsum

/-- A direct estimate for lines 2294–2306. We compare the deviations at vertices
where they have opposite signs. By the mean value theorem we bound the scaled
deviation uniformly by the maximum absolute difference in line 2251. -/
theorem exists_bound_scaled_deviation [Nonempty V] {ϑ : V → ℝ}
    (hϑ : ∀ i, 0 < ϑ i) (hα : 1 < α) (T : ℝ) :
    ∃ C > (0 : ℝ), ∀ (ρ : V) (x y : V → ℝ) (r : ℝ), 0 ≤ r →
      (∀ i, x i ∈ Icc (ϑ i) (ϑ i + T)) → (∀ i, y i ∈ Icc (ϑ i) (ϑ i + T)) →
      (∑ i, x i) = (∑ i, y i) →
      (∀ i, fluctuationPhi α (y i) - fluctuationPhi α (y ρ) =
        fluctuationPhi α (ϑ i) - fluctuationPhi α (ϑ ρ)) →
      r * ‖x - y‖ ≤ C * ‖fluctuationDifference α r ρ x ϑ‖ := by
  obtain ⟨q, _, hq⟩ := Finset.univ.exists_max_image ϑ Finset.univ_nonempty
  let b := max 1 (ϑ q + T)
  let k := b ^ (-α)
  have hk : 0 < k := Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) _
  refine ⟨2 / k, by positivity, ?_⟩
  intro ρ x y r hr hx hy hsum hdiff
  have hbox (i : V) : Icc (ϑ i) (ϑ i + T) ⊆ Ioc 0 b := by
    intro t ht
    exact ⟨(hϑ i).trans_le ht.1, ht.2.trans ((add_le_add_left
      (hq i (Finset.mem_univ i)) T).trans (le_max_right _ _))⟩
  have hd (t : ℝ) (ht : t ∈ Ioc 0 b) := hasDerivAt_fluctuationPhi hα ht.1
  have hf : DifferentiableOn ℝ (fluctuationPhi α) (Ioc 0 b) :=
    fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt
  have hle (t : ℝ) (ht : t ∈ interior (Ioc 0 b)) : deriv (fluctuationPhi α) t ≤ -k := by
    have ht' : t ∈ Ioc 0 b := interior_subset ht
    rw [(hd t ht').deriv]
    exact neg_le_neg (Real.rpow_le_rpow_of_nonpos ht'.1 ht'.2
      (neg_nonpos.mpr (zero_le_one.trans hα.le)))
  have hmv := (convex_Ioc (0 : ℝ) b).image_sub_le_mul_sub_of_deriv_le
    hf.continuousOn (hf.mono interior_subset) hle
  let P (i : V) := r * (fluctuationPhi α (x i) - fluctuationPhi α (y i))
  let Z := fluctuationDifference α r ρ x ϑ
  have hZ (i : V) : Z i = P i - P ρ := by
    unfold Z fluctuationDifference P
    rw [← mul_sub]
    congr 1
    linarith only [hdiff i]
  have hspan (i j : V) : P i - P j ≤ 2 * ‖Z‖ := by
    rw [show P i - P j = Z i - Z j by rw [hZ, hZ]; ring, two_mul]
    apply (le_abs_self _).trans ((abs_sub _ _).trans ?_)
    simpa only [Real.norm_eq_abs] using add_le_add (norm_le_pi_norm Z i) (norm_le_pi_norm Z j)
  have hxy (i : V) (hi : x i ≤ y i) : k * (r * (y i - x i)) ≤ P i := by
    have h := hmv _ (hbox i (hx i)) _ (hbox i (hy i)) hi
    unfold P
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by rw [neg_mul] at h; linarith only [h]) hr
  have hyx (i : V) (hi : y i ≤ x i) : k * (r * (x i - y i)) ≤ -P i := by
    have h := hmv _ (hbox i (hy i)) _ (hbox i (hx i)) hi
    unfold P
    rw [mul_left_comm, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (by rw [neg_mul] at h; linarith only [h]) hr
  have hop (u v : V → ℝ) (hs : (∑ i, u i) = ∑ i, v i) : ∃ j, u j ≤ v j := by
    by_contra! h
    exact hs.not_gt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ h j)
  change r * ‖x - y‖ ≤ 2 / k * ‖Z‖
  rw [← Real.norm_of_nonneg hr, ← norm_smul,
    pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 / k * ‖Z‖)]
  intro i
  rw [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hr, div_mul_eq_mul_div, le_div_iff₀ hk, mul_comm _ k]
  rcases le_total (x i) (y i) with hi | hi
  · obtain ⟨j, hj⟩ := hop y x hsum.symm
    have hn : 0 ≤ -P j := le_trans
      (mul_nonneg hk.le (mul_nonneg hr (sub_nonneg.mpr hj))) (hyx j hj)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hi)]
    exact (hxy i hi).trans (by linarith only [hn, hspan i j])
  · obtain ⟨j, hj⟩ := hop x y hsum
    have hn : 0 ≤ P j := le_trans
      (mul_nonneg hk.le (mul_nonneg hr (sub_nonneg.mpr hj))) (hxy j hj)
    rw [abs_of_nonneg (sub_nonneg.mpr hi)]
    exact (hyx i hi).trans (by linarith only [hn, hspan j i])

end

end NonlinearVRJP
