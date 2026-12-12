/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.Averaging
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Weighted occupation times along a convergent path

For the bracket limit in `paper/main.tex`, lines 2282–2286, we compare
the occupation time of a vertex i with the integral of its invariant
probability. On each short interval we replace the weight by its value
on the limiting path at the left endpoint. We then compare the increments
of the local times at the two endpoints.
-/

public section

open Set MeasureTheory

namespace NonlinearVRJP

private lemma weighted_occupation_increment {s t T c η : ℝ} {b F z : ℝ → ℝ}
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t)
    (hb : ∀ u ∈ Icc 0 T, b u ∈ Icc (0 : ℝ) 1)
    (hz : ∀ u ∈ Icc 0 T, z u - z 0 = ∫ v in (0 : ℝ)..u, b v)
    (hib : IntervalIntegrable b volume 0 T)
    (hiF : IntervalIntegrable (fun u ↦ b u * F u) volume 0 T)
    (hF : ∀ u ∈ Icc s t, |F u - c| ≤ η) :
    |((∫ u in (0 : ℝ)..t, b u * F u) - ∫ u in (0 : ℝ)..s, b u * F u) -
      (z t - z s) * c| ≤ η * (t - s) := by
  have hmem (u : ℝ) (hu : u ∈ Icc 0 T) : u ∈ uIcc 0 T := Icc_subset_uIcc hu
  have h₁ := uIcc_subset_uIcc left_mem_uIcc (hmem t ht)
  have h₂ := uIcc_subset_uIcc left_mem_uIcc (hmem s hs)
  have h₃ := uIcc_subset_uIcc (hmem s hs) (hmem t ht)
  have hi : z t - z s = ∫ u in s..t, b u := by
    rw [← intervalIntegral.integral_interval_sub_left (hib.mono_set h₁) (hib.mono_set h₂),
      ← hz t ht, ← hz s hs, sub_sub_sub_cancel_right]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := s) (b := t) (f := fun u ↦ b u * F u - b u * c) (C := η) (by
      rw [uIoc_of_le hst]
      intro u hu
      have hbu := hb u ⟨hs.1.trans hu.1.le, hu.2.trans ht.2⟩
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hbu.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hbu.2).trans (hF u (Ioc_subset_Icc_self hu)))
  rw [intervalIntegral.integral_sub (hiF.mono_set h₃) ((hib.mono_set h₃).mul_const c),
    intervalIntegral.integral_mul_const, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] at hh
  rwa [intervalIntegral.integral_interval_sub_left (hiF.mono_set h₁) (hiF.mono_set h₂), hi]

variable {V : Type*} [Fintype V] {T : ℝ} {y : ℝ → V → ℝ} {f : (V → ℝ) → ℝ}

private lemma exists_weight_radius (hy : ContinuousOn y (Icc 0 T))
    (hf : ∀ t ∈ Icc 0 T, ContinuousAt f (y t)) {η : ℝ} (hη : 0 < η) :
    ∃ d > (0 : ℝ), ∃ r > (0 : ℝ), ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 T,
      s ≤ u → u - s ≤ r → ∀ z : V → ℝ, ‖z - y u‖ ≤ d → |f z - f (y s)| ≤ η := by
  have hu := (isCompact_Icc.image_of_continuousOn hy).uniformContinuousAt_of_continuousAt f
    (by rintro _ ⟨t, ht, rfl⟩; exact hf t ht)
    (r := {p : ℝ × ℝ | dist p.1 p.2 < η})
    (Metric.mem_uniformity_dist.mpr ⟨η, hη, fun _ _ h ↦ h⟩)
  obtain ⟨a, ha, hfa⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨r, hr, hvar⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hy) (a / 2) (half_pos ha)
  refine ⟨a / 2, half_pos ha, r / 2, half_pos hr, ?_⟩
  intro s hs u hu hsu hus z hz
  have hdist : dist (y s) z < a := by
    refine (dist_triangle _ (y u) _).trans_lt ?_
    have h₁ := hvar s hs u hu (by
      rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsu)]
      exact hus.trans_lt (half_lt_self hr))
    have h₂ : dist (y u) z ≤ a / 2 := by rwa [dist_comm, dist_eq_norm]
    exact (add_lt_add_of_lt_of_le h₁ h₂).trans_eq (add_halves a)
  have h : dist (f (y s)) (f z) < η := hfa hdist (mem_image_of_mem y hs)
  rw [abs_sub_comm, ← Real.dist_eq]
  exact h.le

/-- For a single vertex i, suppose b and p are the rates of increase
of the corresponding entries of x and y. If x is uniformly close to y,
we can approximate the integral of the weight f against b by its integral
along y against p, uniformly in the upper endpoint. -/
theorem exists_delta_weighted_occupation (hT : 0 < T) (hy : ContinuousOn y (Icc 0 T))
    (hf : ∀ t ∈ Icc 0 T, ContinuousAt f (y t))
    {p : ℝ → ℝ} (hp : ContinuousOn p (Icc 0 T))
    (hp0 : ∀ t ∈ Icc 0 T, p t ∈ Icc (0 : ℝ) 1) {i : V}
    (hyi : ∀ t ∈ Icc 0 T, y t i - y 0 i = ∫ s in (0 : ℝ)..t, p s)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ (x : ℝ → V → ℝ) (b : ℝ → ℝ),
      (∀ t ∈ Icc 0 T, ‖x t - y t‖ ≤ δ) →
      (∀ t ∈ Icc 0 T, b t ∈ Icc (0 : ℝ) 1) →
      (∀ t ∈ Icc 0 T, x t i - x 0 i = ∫ s in (0 : ℝ)..t, b s) →
      IntervalIntegrable b volume 0 T →
      IntervalIntegrable (fun s ↦ b s * f (x s)) volume 0 T →
      ∀ t ∈ Icc 0 T, |(∫ s in (0 : ℝ)..t, b s * f (x s)) -
        (∫ s in (0 : ℝ)..t, p s * f (y s))| ≤ ε := by
  have hfy : ContinuousOn (fun s ↦ f (y s)) (Icc 0 T) :=
    fun s hs ↦ (hf s hs).comp_continuousWithinAt (hy s hs)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hfy
  let B := max K 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  let η := ε / (4 * T)
  have hη : 0 < η := div_pos he (by positivity)
  obtain ⟨d, hd, r, hr, hrad⟩ := exists_weight_radius hy hf hη
  obtain ⟨m, hm⟩ := exists_nat_gt (T / r)
  have hm₀ := (div_pos hT hr).trans hm
  have hmr := ((div_lt_iff₀ hr).mp hm).le
  let δ := min d ((ε / 2) / (m * (2 * B)))
  have hδ : 0 < δ := lt_min hd (div_pos (half_pos he) (by positivity))
  refine ⟨δ, hδ, ?_⟩
  intro x b hx hb hxi hib hix
  let X (t : ℝ) := ∫ u in (0 : ℝ)..t, b u * f (x u)
  let Y (t : ℝ) := ∫ u in (0 : ℝ)..t, p u * f (y u)
  have hcoord (s : ℝ) (hs : s ∈ Icc 0 T) : |x s i - y s i| ≤ δ := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (x s - y s) i).trans (hx s hs)
  have hshort : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → t - s ≤ r →
      |(X t - Y t) - (X s - Y s)| ≤ 2 * B * δ + (2 * η) * (t - s) := by
    intro s hs t ht hst hts
    let c := f (y s)
    have hc : |c| ≤ B := by
      rw [← Real.norm_eq_abs]
      exact (hK s hs).trans (le_max_left _ _)
    have hu {u : ℝ} (hu : u ∈ Icc s t) : u ∈ Icc 0 T :=
      ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
    have hvar {u : ℝ} (h : u ∈ Icc s t) := hrad s hs u (hu h) h.1
      ((sub_le_sub h.2 le_rfl).trans hts)
    have hX : |(X t - X s) - (x t i - x s i) * c| ≤ η * (t - s) :=
      weighted_occupation_increment (F := fun u ↦ f (x u)) (z := fun u ↦ x u i)
        hs ht hst hb hxi hib hix fun u h ↦ hvar h _ ((hx u (hu h)).trans (min_le_left _ _))
    have hY : |(Y t - Y s) - (y t i - y s i) * c| ≤ η * (t - s) :=
      weighted_occupation_increment (F := fun u ↦ f (y u)) (z := fun u ↦ y u i)
        hs ht hst hp0 hyi (hp.intervalIntegrable_of_Icc hT.le)
        ((hp.mul hfy).intervalIntegrable_of_Icc hT.le) fun u h ↦ hvar h _ (by simpa using hd.le)
    have hi : |((x t i - x s i) - (y t i - y s i)) * c| ≤ 2 * B * δ := by
      rw [abs_mul, sub_sub_sub_comm]
      exact (mul_le_mul ((abs_sub _ _).trans (add_le_add (hcoord t ht) (hcoord s hs)))
        hc (abs_nonneg _) (by positivity)).trans_eq (by ring)
    calc
      _ = |(((X t - X s) - (x t i - x s i) * c) -
            ((Y t - Y s) - (y t i - y s i) * c)) +
            ((x t i - x s i) - (y t i - y s i)) * c| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans ((add_le_add
        ((abs_sub _ _).trans (add_le_add hX hY)) hi).trans_eq (by ring))
  intro t ht
  have hle := abs_le_of_short_increments (f := fun u ↦ X u - Y u) hr
    (by simp only [X, Y, intervalIntegral.integral_same, sub_self]) hshort m t ht (ht.2.trans hmr)
  have h₁ : m * (2 * B * δ) ≤ ε / 2 := by
    rw [← mul_assoc]
    exact (le_div_iff₀' (by positivity : 0 < (m : ℝ) * (2 * B))).mp (min_le_right _ _)
  refine hle.trans ((add_le_add h₁ (mul_le_mul_of_nonneg_left ht.2
    (show 0 ≤ 2 * η by positivity))).trans_eq ?_)
  unfold η
  field_simp
  ring

end NonlinearVRJP
