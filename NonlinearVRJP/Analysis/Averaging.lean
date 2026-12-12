/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.OdeStability
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import NonlinearVRJP.Analysis.ApproximatePoisson

/-!
# Averaging from the integrated rates on directed edges

Source: `paper/main.tex`, lines 2202–2208 and 2238–2242.

We only need an estimate for one vertex at a time. On a short interval we compare
the increase of its local time with the integral of its invariant probability. We
then sum these estimates over a partition of the entire time interval.
-/

public section

noncomputable section

open SimpleGraph Set MeasureTheory

namespace NonlinearVRJP

/-- By summing the bounds for increments on intervals of length at most r,
we bound the absolute value of f on the first m such intervals. -/
theorem abs_le_of_short_increments {f : ℝ → ℝ} {T r b a : ℝ}
    (hr : 0 < r) (hf : f 0 = 0)
    (h : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → t - s ≤ r →
      |f t - f s| ≤ b + a * (t - s)) (m : ℕ) :
    ∀ t ∈ Icc 0 T, t ≤ m * r → |f t| ≤ m * b + a * t := by
  induction m with
  | zero =>
    intro t ht htr
    have ht0 : t = 0 := le_antisymm (by simpa using htr) ht.1
    simp [ht0, hf]
  | succ m ih =>
    intro t ht htr
    let s := max 0 (t - r)
    have hst : s ≤ t := max_le ht.1 (sub_le_self _ hr.le)
    have hs : s ∈ Icc 0 T := ⟨le_max_left _ _, hst.trans ht.2⟩
    have hsr : s ≤ m * r := by
      refine max_le (mul_nonneg (Nat.cast_nonneg _) hr.le) ?_
      rw [Nat.cast_succ, add_mul, one_mul] at htr
      exact sub_le_iff_le_add.mpr htr
    have hts : t - s ≤ r := sub_le_comm.mp (le_max_right _ _)
    calc
      |f t| = |f s + (f t - f s)| := by rw [add_sub_cancel]
      _ ≤ |f s| + |f t - f s| := abs_add_le _ _
      _ ≤ m * b + a * s + (b + a * (t - s)) :=
        add_le_add (ih s hs hsr) (h s hs t ht hst hts)
      _ = _ := by rw [Nat.cast_succ]; ring

private theorem abs_sub_integral_le {f : ℝ → ℝ} {s t η : ℝ} (hst : s ≤ t)
    (hf : IntervalIntegrable f volume s t) (h : ∀ u ∈ Icc s t, |f s - f u| ≤ η) :
    |(t - s) * f s - ∫ u in s..t, f u| ≤ η * (t - s) := by
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := s) (b := t) (f := fun u ↦ f s - f u) (C := η) (by
      intro u hu
      rw [uIoc_of_le hst] at hu
      rw [Real.norm_eq_abs]
      exact h u (Ioc_subset_Icc_self hu))
  rwa [intervalIntegral.integral_sub intervalIntegrable_const hf,
    intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hst)] at hb

private theorem abs_residual_le_of_short_increments {T r b η : ℝ}
    {x f : ℝ → ℝ} (hr : 0 < r) (hf : ContinuousOn f (Icc 0 T))
    (hvar : ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 T, s ≤ u → u - s ≤ r → |f s - f u| ≤ η)
    (h : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → t - s ≤ r →
      |x t - x s - (t - s) * f s| ≤ b + η * (t - s)) (m : ℕ) :
    ∀ t ∈ Icc 0 T, t ≤ m * r →
      |x t - x 0 - ∫ u in (0 : ℝ)..t, f u| ≤ m * b + (2 * η) * t := by
  refine abs_le_of_short_increments (f := fun t ↦ x t - x 0 - ∫ u in (0 : ℝ)..t, f u)
    hr (by simp) ?_ m
  intro s hs t ht hst hts
  have h₁ : IntervalIntegrable f volume 0 s :=
    (hf.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
  have h₂ : IntervalIntegrable f volume s t :=
    (hf.mono (Icc_subset_Icc hs.1 ht.2)).intervalIntegrable_of_Icc hst
  have hi := abs_sub_integral_le hst h₂ (η := η) fun u hu ↦
    hvar s hs u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩ hu.1 ((sub_le_sub hu.2 le_rfl).trans hts)
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  calc
    _ = |(x t - x s - (t - s) * f s) + ((t - s) * f s - ∫ u in s..t, f u)| := by
      congr 1
      ring
    _ ≤ _ := (abs_add_le _ _).trans ((add_le_add (h s hs t ht hst hts) hi).trans_eq (by ring))

variable {V : Type*} [Fintype V]

private theorem dist_le_of_increment_bounds {X : ℝ → V → ℝ} {T : ℝ}
    (hX : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → ∀ v, X t v - X s v ∈ Icc 0 (t - s))
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    dist (X t) (X s) ≤ t - s := by
  refine (dist_pi_le_iff (sub_nonneg.mpr hst)).mpr fun v ↦ ?_
  rw [Real.dist_eq, abs_of_nonneg (hX s hs t ht hst v).1]
  exact (hX s hs t ht hst v).2

private theorem continuousOn_of_increment_bounds {X : ℝ → V → ℝ} {T : ℝ}
    (hX : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → ∀ v, X t v - X s v ∈ Icc 0 (t - s)) :
    ContinuousOn X (Icc 0 T) := by
  refine LipschitzOnWith.continuousOn (K := 1) (LipschitzOnWith.of_dist_le_mul ?_)
  intro s hs t ht
  simp only [NNReal.coe_one, one_mul]
  rcases le_total s t with h | h
  · rw [dist_comm, dist_comm s t, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
    exact dist_le_of_increment_bounds hX hs ht h
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
  exact dist_le_of_increment_bounds hX ht hs h

variable [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A uniform bound on the generator tested against all functions of absolute value
at most one suffices for the integral estimate at the fixed vertex `j`. The functions
`H e` are the rescaled cumulative rates for the directed edges. -/
theorem exists_delta_of_generator_bound (hconn : G.Connected)
    (ϑ : V → ℝ) (hϑ : ∀ i, 0 < ϑ i) (α T : ℝ) (hT : 0 < T)
    (j : V) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (X : ℝ → V → ℝ) (H : G.Dart → ℝ → ℝ),
      X 0 = ϑ →
      (∀ t ∈ Icc 0 T, ∀ v, X t v ∈ Icc (ϑ v) (ϑ v + T)) →
      (∀ t ∈ Icc 0 T, ∑ v, X t v = ∑ v, ϑ v + t) →
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → ∀ v, X t v - X s v ∈ Icc 0 (t - s)) →
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → ∀ e : G.Dart,
        X s e.snd ^ α * (X t e.fst - X s e.fst) ≤ H e t - H e s ∧
        H e t - H e s ≤ X t e.snd ^ α * (X t e.fst - X s e.fst)) →
      (∀ q : V → ℝ, (∀ v, |q v| ≤ 1) → ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
        |∑ e : G.Dart, (H e t - H e s) * (q e.snd - q e.fst)| ≤ δ) →
      ∀ t ∈ Icc 0 T, |X t j - ϑ j - ∫ s in (0 : ℝ)..t, X s j ^ α / ∑ u, X s u ^ α| ≤ ε := by
  classical
  let η := ε / (4 * T)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨B, hB, r, hr, hstep⟩ := Poisson.exists_interval_estimate hconn hϑ α T j hη
  let b : V → ℝ := fun i ↦ ϑ i + T
  let F : (V → ℝ) → V → ℝ := fun x i ↦ x i ^ α / ∑ u, x u ^ α
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_normalized_rpow hϑ b α
  change LipschitzOnWith K F (Icc ϑ b) at hK
  let a := min r (η / (K + 1 : ℝ))
  have ha : 0 < a := lt_min hr (div_pos hη (by positivity))
  obtain ⟨m, hm⟩ := exists_nat_gt (T / a)
  have hm0 := (div_pos hT ha).trans hm
  have hmr : T ≤ m * a := ((div_lt_iff₀ ha).mp hm).le
  let δ := (ε / 2) / (m * B)
  have hδ : 0 < δ := div_pos (half_pos hε) (mul_pos hm0 hB)
  refine ⟨δ, hδ, ?_⟩
  intro X H hinit hbox hsum hX hH hgen
  have hmem : MapsTo X (Icc 0 T) (Icc ϑ b) :=
    fun t ht ↦ ⟨fun v ↦ (hbox t ht v).1, fun v ↦ (hbox t ht v).2⟩
  let f (s : ℝ) := F (X s) j
  have hf : ContinuousOn f (Icc 0 T) :=
    (continuous_apply j).comp_continuousOn
      (hK.continuousOn.comp (continuousOn_of_increment_bounds hX) hmem)
  have hvar : ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 T, s ≤ u → u - s ≤ a → |f s - f u| ≤ η := by
    intro s hs u hu hsu hus
    have hdist := dist_le_of_increment_bounds hX hs hu hsu
    have hle : dist (F (X u)) (F (X s)) ≤ η := by
      calc
        _ ≤ K * dist (X u) (X s) := hK.dist_le_mul _ (hmem hu) _ (hmem hs)
        _ ≤ ((K : ℝ) + 1) * (u - s) :=
          mul_le_mul (le_add_of_nonneg_right zero_le_one) hdist dist_nonneg (by positivity)
        _ ≤ η := (le_div_iff₀' (by positivity : 0 < (K : ℝ) + 1)).mp
          (hus.trans (min_le_right _ _))
    rw [abs_sub_comm, ← Real.dist_eq]
    exact (dist_pi_le_iff hη.le).mp hle j
  have hshort : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → t - s ≤ a →
      |X t j - X s j - (t - s) * f s| ≤ B * δ + η * (t - s) := by
    intro s hs t ht hst hts
    have hdist := (dist_le_of_increment_bounds hX hs ht hst).trans
      (hts.trans (min_le_left _ _))
    have hle := hstep (X s) (hmem hs) (X t) (hmem ht)
      (fun i ↦ sub_nonneg.mp (hX s hs t ht hst i).1) hdist
      (fun e ↦ H e t - H e s) (hH s hs t ht hst) δ hδ.le
      (fun q hq ↦ hgen q hq s hs t ht hst)
    rw [Finset.sum_sub_distrib, hsum t ht, hsum s hs, add_sub_add_left_eq_sub] at hle
    exact hle
  intro t ht
  have hle := abs_residual_le_of_short_increments (x := fun u ↦ X u j)
    ha hf hvar hshort m t ht (ht.2.trans hmr)
  rw [hinit] at hle
  refine hle.trans ?_
  calc
    _ ≤ m * (B * δ) + (2 * η) * T :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.2 (by positivity))
    _ = ε := by
      rw [← mul_assoc, show (m : ℝ) * B * δ = ε / 2 from
        mul_div_cancel₀ _ (mul_pos hm0 hB).ne']
      unfold η
      field_simp
      ring

end NonlinearVRJP
