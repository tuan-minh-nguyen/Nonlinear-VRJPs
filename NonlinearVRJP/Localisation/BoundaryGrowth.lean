/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison across a partition

In the proof of Proposition 5.11 (`paper/main.tex`, lines 1810–2111), we
count all crossings from one side of the partition to the common neighbours.
Write `F` for their sum. If all the adjacent local time sums are large compared
with `F m`, the number of returns up to the first time `F` reaches `K * F m`
is bounded by a fixed multiple of `F m`, independently of `K`. For large `K`
this contradicts the balance of crossings.
-/

public section

open Finset Filter Topology

namespace NonlinearVRJP

private lemma small_power_bound {β A d r : ℝ} (hβ : 1 < β) (hA : 0 < A)
    (hd : 0 < d) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, 0 < x → 0 < y → x < δ * y →
      d * (A * x) ≤ r * y ∧ (A * x) ^ β * y ^ (1 - β) ≤ x := by
  have hp : 0 < β - 1 := sub_pos.mpr hβ
  have hcont : Continuous (fun t : ℝ ↦ A ^ β * t ^ (β - 1)) :=
    continuous_const.mul (Real.continuous_rpow_const hp.le)
  have hh : ∀ᶠ t : ℝ in 𝓝 0, A ^ β * t ^ (β - 1) < 1 := by
    apply hcont.continuousAt.eventually (gt_mem_nhds _)
    simp [Real.zero_rpow hp.ne']
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨min δ (r / (d * A)), by positivity, ?_⟩
  intro x y hx hy hxy
  have hratio := (div_lt_iff₀ hy).mpr hxy
  constructor
  · have hl := (div_lt_div_iff₀ hy (show 0 < d * A by positivity)).mp
      (hratio.trans_le (min_le_right _ _))
    linarith
  · have hs := h (y := x / y) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hx hy)]
      exact hratio.trans_le (min_le_left _ _))
    have heq : (A * x) ^ β * y ^ (1 - β) = A ^ β * (x / y) ^ (β - 1) * x := by
      rw [Real.mul_rpow hA.le hx.le, Real.div_rpow hx.le hy.le,
        Real.rpow_sub_one hx.ne', Real.rpow_sub_one hy.ne', Real.rpow_sub hy, Real.rpow_one]
      field_simp
    rw [heq]
    exact mul_le_of_le_one_left hx.le hs.le

variable {ι : Type*} {s : Finset ι} {F : ℕ → ℝ} {R y : ℕ → ι → ℝ}

private lemma exists_boundary_ratio (hs : s.Nonempty)
    (hF : Tendsto F atTop atTop) (hR : ∀ n i, 0 ≤ R n i)
    (hy : ∀ n i, 0 < y n i)
    (hbal : ∀ᶠ m in atTop, ∀ n ≥ m,
      |(F n - F m) - ∑ i ∈ s, (R n i - R m i)| ≤ 1)
    (hret : ∀ i ∈ s, ∃ B : ℝ, 0 < B ∧ ∀ K : ℝ, 0 < K →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in atTop, ∀ n ≥ m, (∀ k, m ≤ k → k < n → F k < K * F m) →
        F m < δ * y m i → R n i ≤ B * (F m + R m i + 1)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in atTop, ∃ i ∈ s, δ * y m i ≤ F m := by
  classical
  choose! B hB hret' using hret
  let K := 4 * (∑ i ∈ s, B i) + 2
  have hb := sum_pos hB hs
  have hK : 0 < K := by unfold K; positivity
  choose! δ hδ hbound using fun i hi ↦ hret' i hi K hK
  obtain ⟨i, hi, hmin⟩ := s.exists_min_image δ hs
  obtain ⟨p, hp⟩ := hbal.exists
  let D := |F p - ∑ i ∈ s, R p i| + 1
  have hdiff : ∀ᶠ n in atTop, |F n - ∑ i ∈ s, R n i| ≤ D := by
    filter_upwards [eventually_ge_atTop p] with n hn
    have ht := hp n hn
    rw [sum_sub_distrib, abs_le] at ht
    have hh := abs_le.mp (le_refl |F p - ∑ i ∈ s, R p i|)
    unfold D
    rw [abs_le]
    constructor <;> linarith only [ht, hh]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hdiff
  refine ⟨δ i, hδ i hi, ?_⟩
  filter_upwards [eventually_ge_atTop N, hF.eventually (eventually_ge_atTop D),
    hF.eventually (eventually_ge_atTop 1), (eventually_all_finset s).mpr hbound]
    with m hm hD hm1 hB'
  by_contra! hsmall
  have hex : ∃ n, m ≤ n ∧ K * F m ≤ F n :=
    ((eventually_ge_atTop m).and (hF.eventually (eventually_ge_atTop _))).exists
  let n := Nat.find hex
  obtain ⟨hmn, hlarge⟩ := Nat.find_spec hex
  have hfirst (k : ℕ) (hk : m ≤ k) (hkn : k < n) : F k < K * F m :=
    lt_of_not_ge (fun h ↦ Nat.find_min hex hkn ⟨hk, h⟩)
  have hsum : ∑ j ∈ s, R n j ≤ (∑ j ∈ s, B j) * (4 * F m) := by
    rw [sum_mul]
    refine sum_le_sum fun j hj ↦ ?_
    have hrj := single_le_sum (f := R m) (fun a _ ↦ hR m a) hj
    have hlow := (abs_le.mp (hN m hm)).1
    have hδj := (hsmall j hj).trans_le (mul_le_mul_of_nonneg_right
      (hmin j hj) (hy m j).le)
    exact (hB' j hj n hmn hfirst hδj).trans (mul_le_mul_of_nonneg_left
      (by linarith only [hrj, hlow, hD, hm1]) (hB j hj).le)
  have hu := (abs_le.mp (hN n (hm.trans hmn))).2
  change K * F m ≤ F n at hlarge
  unfold K at hlarge
  linarith only [hlarge, hsum, hu, hD, hm1]

/-- We compare the time at a departure vertex with a neighbouring sum on
the other side. The two edges need not be the same. -/
theorem exists_comparable_boundary_times {J x : ℕ → ι → ℝ} {β r : ℝ} {d : ι → ℝ}
    (hs : s.Nonempty) (hβ : 1 < β) (hr : 0 < r) (hd : ∀ i ∈ s, 0 < d i)
    (hJ : ∀ n i, 0 ≤ J n i) (hR : ∀ n i, 0 ≤ R n i)
    (hx : ∀ n i, 0 < x n i) (hy : ∀ n i, 0 < y n i)
    (htop : ∀ i ∈ s, Tendsto (fun n ↦ J n i) atTop atTop)
    (hlim : ∀ i ∈ s, ∃ b : ℝ, 0 < b ∧ Tendsto (fun n ↦ J n i / x n i) atTop (𝓝 b))
    (hbal : ∀ᶠ m in atTop, ∀ n ≥ m,
      |(∑ i ∈ s, (J n i - J m i)) - ∑ i ∈ s, (R n i - R m i)| ≤ 1)
    (hret : ∀ i ∈ s, ∃ B : ℝ, 0 < B ∧ ∀ᶠ m in atTop, ∀ n ≥ m, ∀ z : ℝ, 0 < z →
      (∀ k, m ≤ k → k < n → x k i ≤ z) → d i * z ≤ r * y m i →
        R n i ≤ B * z ^ β * y m i ^ (1 - β) + B * R m i + B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m in atTop, ∃ i ∈ s, ∃ j ∈ s, ε * y m i ≤ x m j := by
  classical
  let F := fun n ↦ ∑ i ∈ s, J n i
  have hle (n : ℕ) (i : ι) (hi : i ∈ s) : J n i ≤ F n :=
    single_le_sum (f := J n) (fun j _ ↦ hJ n j) hi
  obtain ⟨i₀, hi₀⟩ := hs
  have hs : s.Nonempty := ⟨i₀, hi₀⟩
  have hF : Tendsto F atTop atTop := tendsto_atTop_mono
    (fun n ↦ hle n i₀ hi₀) (htop i₀ hi₀)
  choose! b hb hlim' using hlim
  have hbal' : ∀ᶠ m in atTop, ∀ n ≥ m,
      |(F n - F m) - ∑ i ∈ s, (R n i - R m i)| ≤ 1 := by
    simpa only [F, sum_sub_distrib] using hbal
  have hmain : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in atTop, ∃ i ∈ s, δ * y m i ≤ F m := by
    refine exists_boundary_ratio hs hF hR hy hbal' ?_
    intro i hi
    obtain ⟨B, hB, hreturn⟩ := hret i hi
    refine ⟨B, hB, ?_⟩
    intro K hK
    have hbi := hb i hi
    let A := K / (b i / 2)
    have hA : 0 < A := by unfold A; positivity
    obtain ⟨δ, hδ, hsmall⟩ := small_power_bound hβ hA (hd i hi) hr
    have hlo := (tendsto_order.mp (hlim' i hi)).1 _ (half_lt_self hbi)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hlo
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [eventually_ge_atTop N, hreturn, hF.eventually (eventually_gt_atTop 0)]
      with m hm hrm hfm
    intro n hmn hfirst hratio
    obtain ⟨hdm, hpm⟩ := hsmall (F m) (y m i) hfm (hy m i) hratio
    have hcap (k : ℕ) (hk : m ≤ k) (hkn : k < n) : x k i ≤ A * F m := by
      have ht := (lt_div_iff₀ (hx k i)).mp (hN k (hm.trans hk))
      unfold A
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm (x k i)]
      exact (ht.le.trans (hle k i hi)).trans (hfirst k hk hkn).le
    have ht := hrm n hmn (A * F m) (mul_pos hA hfm) hcap hdm
    linarith only [ht, mul_le_mul_of_nonneg_left hpm hB.le]
  obtain ⟨δ, hδ, hm⟩ := hmain
  have hupper : ∀ᶠ n in atTop, ∀ i ∈ s, J n i ≤ 2 * b i * x n i := by
    refine (eventually_all_finset s).mpr fun i hi ↦ ?_
    filter_upwards [(tendsto_order.mp (hlim' i hi)).2 (2 * b i) (by linarith [hb i hi])]
      with n hn
    exact ((div_lt_iff₀ (hx n i)).mp hn).le
  have hsum : 0 < ∑ i ∈ s, 2 * b i := sum_pos (fun i hi ↦ mul_pos two_pos (hb i hi)) hs
  refine ⟨δ / (∑ i ∈ s, 2 * b i), div_pos hδ hsum, ?_⟩
  filter_upwards [hm, hupper] with m h hm'
  obtain ⟨i, hi, hδi⟩ := h
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (x m) hs
  refine ⟨i, hi, j, hj, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hsum, mul_comm (x m j), sum_mul]
  exact hδi.trans (sum_le_sum fun k hk ↦ (hm' k hk).trans
    (mul_le_mul_of_nonneg_left (hmax k hk) (mul_pos two_pos (hb k hk)).le))

end NonlinearVRJP
