/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.RescaledOccupation
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import NonlinearVRJP.Analysis.QuantitativeIntegral
import NonlinearVRJP.Provider.LocalTimeLLN

/-!
# A pathwise estimate for Lemma 6.1

For the rescaled process in `paper/main.tex`, lines 2202–2208 and 2237–2242,
we express the centred observable as a sum over vertices. We then apply integration
by parts separately to each centred occupation indicator. The constant depends
only on the observable, the initial local times and the time horizon.
-/

public section

open Set MeasureTheory
open scoped NNReal

namespace NonlinearVRJP

variable {V : Type*} [Fintype V] {ϑ : V → ℝ} {T α : ℝ}

/-- We prove compactness of the set of local times in line 2203. -/
theorem isCompact_rescaled_region (ϑ : V → ℝ) (T : ℝ) :
    IsCompact {z : V → ℝ | ϑ ≤ z ∧ ∑ v, z v ≤ ∑ v, ϑ v + T} := by
  refine (isCompact_Icc (a := ϑ) (b := fun v ↦ ϑ v + T)).of_isClosed_subset ?_ ?_
  · exact isClosed_Ici.inter (isClosed_le (continuous_finsetSum _ fun i _ ↦ continuous_apply i)
      continuous_const)
  · intro z hz
    refine ⟨hz.1, fun v ↦ ?_⟩
    have h := Finset.single_le_sum (f := fun j ↦ z j - ϑ j)
      (fun j _ ↦ sub_nonneg.mpr (hz.1 j)) (Finset.mem_univ v)
    rw [Finset.sum_sub_distrib] at h
    exact sub_le_iff_le_add'.mp (h.trans (sub_le_iff_le_add'.mpr hz.2))

private theorem lipschitz_rescaled_of_increments {x : ℝ → V → ℝ}
    (hinc : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ∀ i, x t i - x s i ∈ Icc 0 (t - s)) :
    LipschitzOnWith 1 x (Icc 0 T) := by
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro s hs t ht
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  apply (dist_pi_le_iff (abs_nonneg _)).mpr
  intro i
  rw [Real.dist_eq]
  rcases le_total t s with h | h
  · rw [abs_of_nonneg (hinc t ht s hs h i).1, abs_of_nonneg (sub_nonneg.mpr h)]
    exact (hinc t ht s hs h i).2
  · rw [abs_sub_comm, abs_sub_comm s, abs_of_nonneg (hinc s hs t ht h i).1,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact (hinc s hs t ht h i).2

private theorem exists_observable_bounds {K : Set (V → ℝ)} (hK : IsCompact K)
    {f : (V → ℝ) → ℝ} (hf : ∀ z ∈ K, ContDiffAt ℝ 1 f z) :
    ∃ C : ℝ, ∃ D : ℝ≥0, 0 ≤ C ∧ (∀ z ∈ K, |f z| ≤ C) ∧ LipschitzOnWith D f K := by
  have hl : LocallyLipschitzOn K f := by
    intro z hz
    obtain ⟨D, U, hU, hD⟩ := (hf z hz).exists_lipschitzOnWith
    exact ⟨D, U, mem_nhdsWithin_of_mem_nhds hU, hD⟩
  obtain ⟨D, hD⟩ := hl.exists_lipschitzOnWith_of_compact hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hl.continuousOn
  exact ⟨|C|, D, abs_nonneg _, fun z hz ↦ by
    rw [← Real.norm_eq_abs]
    exact (hC z hz).trans (le_abs_self C), hD⟩

variable [Nontrivial V] [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

/-- **Lemma 6.1**, pathwise estimate. We bound the integrated difference between
the observed value and its invariant average by a constant times the largest
error in the integrated occupation probabilities, uniformly on `[0,T]`. -/
theorem exists_rescaled_averaging_bound (hconn : G.Connected) (hϑ : ∀ v, 0 < ϑ v)
    (hα : 1 < α) (ρ : V) (hT : 0 < T) (f : V → (V → ℝ) → ℝ)
    (hf : ∀ i z, z ∈ {z : V → ℝ | ϑ ≤ z ∧ ∑ v, z v ≤ ∑ v, ϑ v + T} →
      ContDiffAt ℝ 1 (f i) z) :
    ∃ C ≥ (0 : ℝ), ∀ χ : G.Dart → ℕ → ℝ, (∀ e k, 0 ≤ χ e k) →
      (∀ e, ¬ BddAbove (Set.range fun m ↦ ∑ k ∈ Finset.range m, χ e k)) →
      ∀ n : ℝ, 0 < n →
      let g := neighborSet_nonempty_of_connected hconn
      let ℓ := fun i ↦ n * ϑ i
      let x := fun t v ↦ localTime g (fun u ↦ u ^ α) ℓ ρ χ v (n * t) / n
      let X := fun t ↦ position g (fun u ↦ u ^ α) ℓ ρ χ (n * t)
      let F := fun s ↦ f (X s) (x s) - ∑ i, (x s i ^ α / ∑ v, x s v ^ α) * f i (x s)
      IntervalIntegrable F volume 0 T ∧ ∀ B : ℝ, 0 ≤ B →
        (∀ i, ∀ t ∈ Icc 0 T, |x t i - ϑ i -
          ∫ s in (0 : ℝ)..t, x s i ^ α / ∑ v, x s v ^ α| ≤ B) →
        ∀ t ∈ Icc 0 T, |∫ s in (0 : ℝ)..t, F s| ≤ C * B := by
  let K := {z : V → ℝ | ϑ ≤ z ∧ ∑ v, z v ≤ ∑ v, ϑ v + T}
  choose C D hC hc hD using fun i ↦ exists_observable_bounds
    (isCompact_rescaled_region ϑ T) (hf i)
  refine ⟨∑ i, (C i + D i * T), Finset.sum_nonneg fun i _ ↦
    add_nonneg (hC i) (mul_nonneg (D i).coe_nonneg hT.le), ?_⟩
  intro χ hχ hdiv n hn g ℓ x X F
  obtain ⟨hx₀, hx, hsum, hinc⟩ := Provider.rescaled_path_properties hconn hϑ hα ρ hχ hdiv hn T
  change x 0 = ϑ at hx₀
  have hmap : MapsTo x (Icc 0 T) K := fun t ht ↦
    ⟨fun i ↦ (hx t ht i).1, (hsum t ht).le.trans (add_le_add le_rfl ht.2)⟩
  have hxl : LipschitzOnWith 1 x (Icc 0 T) := lipschitz_rescaled_of_increments hinc
  have hfl (i : V) : LipschitzOnWith (D i) (fun t ↦ f i (x t)) (Icc 0 T) := by
    simpa only [mul_one, Function.comp_def] using (hD i).comp hxl hmap
  let p := fun i t ↦ x t i ^ α / ∑ v, x t v ^ α
  have hp (t : ℝ) (ht : t ∈ Icc 0 T) (i : V) : 0 < x t i :=
    (hϑ i).trans_le (hx t ht i).1
  have hpc (i : V) : ContinuousOn (p i) (Icc 0 T) := by
    have hpw (j : V) : ContinuousOn (fun t ↦ x t j ^ α) (Icc 0 T) :=
      ((continuous_apply j).comp_continuousOn hxl.continuousOn).rpow_const fun t ht ↦
        Or.inl (hp t ht j).ne'
    exact (hpw i).div (continuousOn_finsetSum _ fun j _ ↦ hpw j) fun t ht ↦
      (Finset.sum_pos (fun j _ ↦ Real.rpow_pos_of_pos (hp t ht j) α) Finset.univ_nonempty).ne'
  let b := fun i t ↦ if X t = i then (1 : ℝ) else 0
  have hb (i : V) : (∀ t ∈ Icc 0 T, x t i - x 0 i = ∫ u in (0 : ℝ)..t, b i u) ∧
      IntervalIntegrable (b i) volume 0 T := by
    have h := rescaled_occupation hconn hϑ hα ρ hχ hdiv hn hT i
      (f := fun _ ↦ 1) (fun _ _ ↦ continuousAt_const)
    exact ⟨h.1, h.2.1⟩
  let d := fun i t ↦ b i t - p i t
  have hd (i : V) : IntervalIntegrable (d i) volume 0 T :=
    (hb i).2.sub ((hpc i).intervalIntegrable_of_Icc hT.le)
  let u := fun i t ↦ f i (x t) * d i t
  have hu (i : V) : IntervalIntegrable (u i) volume 0 T :=
    (hd i).continuousOn_mul (by rw [uIcc_of_le hT.le]; exact (hfl i).continuousOn)
  have heq : F = fun t ↦ ∑ i, u i t := by
    ext t
    simp only [u, d, mul_sub, Finset.sum_sub_distrib]
    simp [b, F, p, mul_comm]
  rw [heq]
  refine ⟨?_, ?_⟩
  · rw [show (fun t ↦ ∑ i, u i t) = ∑ i, u i from by ext t; rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum Finset.univ (fun i _ ↦ hu i)
  intro B hB hbound t ht
  have hsub (s : ℝ) (hs : s ∈ Icc 0 T) : uIcc 0 s ⊆ uIcc 0 T :=
    uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hs)
  rw [intervalIntegral.integral_finsetSum (fun i _ ↦ (hu i).mono_set (hsub t ht)),
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  apply abs_integral_mul_le_of_primitive (hfl i) (fun s hs ↦ hc i (x s) (hmap hs)) (hd i) hB _ ht
  intro s hs
  unfold d
  rw [intervalIntegral.integral_sub ((hb i).2.mono_set (hsub s hs))
    (((hpc i).intervalIntegrable_of_Icc hT.le).mono_set (hsub s hs)), ← (hb i).1 s hs, hx₀]
  exact hbound i s hs

end NonlinearVRJP
