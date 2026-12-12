/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.Decomposition

/-!
# Uniform bounds on finite time intervals

For Proposition 5.1(a) (`paper/main.tex`, lines 882–907) we bound M on
every finite time interval. Each local time at time t lies between its
initial value and its initial value plus t. We bound φ and its full
generator on the corresponding compact set, uniformly in the vertices.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace NonlinearVRJP

open Poisson

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {w : ℝ → ℝ} {c : ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t)
  (hc : ∀ v, c ≤ ℓ v) (hC : ContDiffOn ℝ 1 w (Ici c))

/-- Both terms of the generator in the compensator of line 874. -/
def phiGenerator (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) (w : ℝ → ℝ)
    (i j k : V) (z : V → ℝ) : ℝ :=
  phiPartial G c w i j k z +
    gen G (fun v ↦ w (z v)) (phiAt G (fun v ↦ w (z v)) i j) k

include hconn hw hC in
theorem continuousOn_phiGenerator (i j k : V) :
    ContinuousOn (phiGenerator G c w i j k) {z | ∀ v, c ≤ z v} := by
  refine (continuousOn_phiPartial hconn hw hC i j k).add ?_
  have hφ (v : V) := (contDiffOn_phiAt hconn hw hC i j v).continuousOn
  refine continuousOn_finsetSum _ fun v _ ↦ ?_
  have hW : ContinuousOn (fun z : V → ℝ ↦ w (z v)) {z | ∀ a, c ≤ z a} :=
    hC.continuousOn.comp (continuous_apply v).continuousOn fun z hz ↦ hz v
  exact hW.mul ((hφ v).sub (hφ k))

omit [DecidableEq V] in
private lemma exists_bound_on_box (hℓ : ∀ v, c ≤ ℓ v) (T : ℝ)
    (f : V → V → V → (V → ℝ) → ℝ)
    (hf : ∀ i j k, ContinuousOn (f i j k) {z | ∀ v, c ≤ z v}) :
    ∃ C ≥ 0, ∀ i j k z, z ∈ Icc ℓ (fun v ↦ ℓ v + T) → ‖f i j k z‖ ≤ C := by
  let F := fun z (q : V × V × V) ↦ f q.1 q.2.1 q.2.2 z
  have hF : ContinuousOn F (Icc ℓ (fun v ↦ ℓ v + T)) :=
    continuousOn_pi.mpr fun q ↦ (hf q.1 q.2.1 q.2.2).mono fun z hz v ↦ (hℓ v).trans (hz.1 v)
  obtain ⟨C, h⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  exact ⟨max C 0, le_max_right _ _, fun i j k z hz ↦
    (norm_le_pi_norm (F z) (i, j, k)).trans ((h z hz).trans (le_max_left _ _))⟩

variable [G.LocallyFinite] {hG : ∀ v, (G.neighborSet v).Nonempty}

include hconn hw hc hC in
/-- The bound is uniform in the initial vertex, the pair, the nonnegative
clock array and the observation time in [0, T]. -/
theorem exists_bound_compensatedPhi (hG : ∀ v, (G.neighborSet v).Nonempty)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ C ≥ 0, ∀ (ρ : V) (χ : G.Dart → ℕ → ℝ), (∀ e n, 0 ≤ χ e n) →
      ∀ i j t, t ∈ Icc 0 T → |compensatedPhi hG c w ℓ ρ χ i j t| ≤ C := by
  obtain ⟨B, hB, hφ⟩ := exists_bound_on_box hc T
    (fun i j k z ↦ phiAt G (fun v ↦ w (z v)) i j k)
    (fun i j k ↦ (contDiffOn_phiAt hconn hw hC i j k).continuousOn)
  obtain ⟨D, hD, hgen⟩ := exists_bound_on_box hc T (phiGenerator G c w)
    (continuousOn_phiGenerator hconn hw hC)
  refine ⟨B + B + D * T, by positivity, ?_⟩
  intro ρ χ hχ i j t ht
  let L := fun u v ↦ localTime hG w ℓ ρ χ v u
  let X := position hG w ℓ ρ χ
  have hL (u) (hu : u ∈ Icc 0 T) : L u ∈ Icc ℓ (fun v ↦ ℓ v + T) :=
    ⟨fun v ↦ (localTime_mem_Icc hw hc hχ v hu.1).1,
      fun v ↦ (localTime_mem_Icc hw hc hχ v hu.1).2.trans (add_le_add_right hu.2 _)⟩
  have h0 : ℓ ∈ Icc ℓ (fun v ↦ ℓ v + T) := ⟨le_rfl, fun _ ↦ le_add_of_nonneg_right hT⟩
  have hI : ‖∫ u in (0 : ℝ)..t, phiGenerator G c w i j (X u) (L u)‖ ≤ D * |t - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le ht.1]
    exact fun u hu ↦ hgen i j (X u) _ (hL u ⟨hu.1.le, hu.2.trans ht.2⟩)
  rw [sub_zero, abs_of_nonneg ht.1] at hI
  rw [← Real.norm_eq_abs, compensatedPhi]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (hφ i j (X t) _ (hL t ht)) (hφ i j ρ _ h0)))
    (hI.trans (mul_le_mul_of_nonneg_left ht.2 hD)))

end NonlinearVRJP
