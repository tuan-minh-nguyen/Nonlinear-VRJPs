/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.BracketPredictable
import Mathlib.Tactic.Ring

/-!
# Quadratic covariation by polarisation

For `paper/main.tex`, lines 2266–2268, we apply the square martingale
identities for three pairs of vertices. We give the predictable term as
a difference of continuous nondecreasing processes starting at zero.
The same proof allows a deterministic rescaling of time and space.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {X Y Z : ℝ≥0 → Ω → ℝ}

private lemma martingale_at_scaled_time (h : Martingale X ℱ P)
    {𝒢 : Filtration ℝ≥0 mΩ} {n : ℝ≥0} (he : ∀ t, 𝒢 t = ℱ (n * t)) :
    Martingale (fun t ↦ X (n * t)) 𝒢 P := by
  constructor
  · intro t
    rw [he]
    exact h.stronglyMeasurable _
  · intro i j hij
    rw [he]
    exact h.condExp_ae_eq (mul_le_mul_of_nonneg_left hij zero_le)

/-- The predictable covariation at the new scale is obtained by
polarising the three square compensators at the original scale. -/
theorem martingale_polarization (hx : Martingale X ℱ P) (hy : Martingale Y ℱ P)
    {A B C : ℝ≥0 → Ω → ℝ}
    (ha : IsStronglyPredictable ℱ A) (hb : IsStronglyPredictable ℱ B)
    (hc : IsStronglyPredictable ℱ C)
    (pa : ∀ ω, A 0 ω = 0 ∧ Continuous (fun t ↦ A t ω) ∧ Monotone (fun t ↦ A t ω))
    (pb : ∀ ω, B 0 ω = 0 ∧ Continuous (fun t ↦ B t ω) ∧ Monotone (fun t ↦ B t ω))
    (pc : ∀ ω, C 0 ω = 0 ∧ Continuous (fun t ↦ C t ω) ∧ Monotone (fun t ↦ C t ω))
    (hxa : Martingale (fun t ω ↦ X t ω ^ 2 - A t ω) ℱ P)
    (hyb : Martingale (fun t ω ↦ Y t ω ^ 2 - B t ω) ℱ P)
    (hzc : Martingale (fun t ω ↦ Z t ω ^ 2 - C t ω) ℱ P)
    (heq : ∀ᵐ ω ∂P, ∀ t, X t ω - Y t ω = Z t ω)
    {𝒢 : Filtration ℝ≥0 mΩ} {n : ℝ≥0} (he : ∀ t, 𝒢 t = ℱ (n * t)) (D : ℝ) :
    let U := fun t ω ↦ D * X (n * t) ω
    let V := fun t ω ↦ D * Y (n * t) ω
    let H := fun t ω ↦ D ^ 2 * (A (n * t) ω + B (n * t) ω - C (n * t) ω) / 2
    Martingale U 𝒢 P ∧ Martingale V 𝒢 P ∧ IsStronglyPredictable 𝒢 H ∧
      (∀ ω, ∃ f g : ℝ≥0 → ℝ, f 0 = 0 ∧ g 0 = 0 ∧ Continuous f ∧ Continuous g ∧
        Monotone f ∧ Monotone g ∧ ∀ t, H t ω = f t - g t) ∧
      Martingale (fun t ω ↦ U t ω * V t ω - H t ω) 𝒢 P := by
  intro U V H
  let a := fun t ω ↦ (D ^ 2 / 2) * (A (n * t) ω + B (n * t) ω)
  let b := fun t ω ↦ (D ^ 2 / 2) * C (n * t) ω
  have hd : 0 ≤ D ^ 2 / 2 := by positivity
  have hn : Monotone (fun t ↦ n * t) := fun _ _ h ↦ mul_le_mul_of_nonneg_left h zero_le
  have ha' (ω) : Continuous (fun t ↦ a t ω) ∧ Monotone (fun t ↦ a t ω) :=
    ⟨continuous_const.mul (((pa ω).2.1.add (pb ω).2.1).comp (continuous_const.mul continuous_id)),
      fun _ _ h ↦ mul_le_mul_of_nonneg_left
        (add_le_add ((pa ω).2.2 (hn h)) ((pb ω).2.2 (hn h))) hd⟩
  have hb' (ω) : Continuous (fun t ↦ b t ω) ∧ Monotone (fun t ↦ b t ω) :=
    ⟨continuous_const.mul ((pc ω).2.1.comp (continuous_const.mul continuous_id)),
      fun _ _ h ↦ mul_le_mul_of_nonneg_left ((pc ω).2.2 (hn h)) hd⟩
  have hp : IsStronglyPredictable 𝒢 H := by
    have hpa : IsStronglyPredictable 𝒢 a := by
      refine isStronglyPredictable_of_continuous_mono ?_ (fun ω ↦ (ha' ω).1) (fun ω ↦ (ha' ω).2)
      intro t
      rw [he]
      exact stronglyMeasurable_const.mul ((ha.stronglyAdapted _).add (hb.stronglyAdapted _))
    have hpb : IsStronglyPredictable 𝒢 b := by
      refine isStronglyPredictable_of_continuous_mono ?_ (fun ω ↦ (hb' ω).1) (fun ω ↦ (hb' ω).2)
      intro t
      rw [he]
      exact stronglyMeasurable_const.mul (hc.stronglyAdapted _)
    rw [show H = a - b by ext t ω; simp only [H, a, b, Pi.sub_apply]; ring]
    unfold IsStronglyPredictable at hpa hpb ⊢
    exact hpa.sub hpb
  have hu : Martingale U 𝒢 P := (martingale_at_scaled_time hx he).smul D
  have hv : Martingale V 𝒢 P := (martingale_at_scaled_time hy he).smul D
  refine ⟨hu, hv, hp, ?_, ?_⟩
  · intro ω
    refine ⟨fun t ↦ a t ω, fun t ↦ b t ω, by simp [a, (pa ω).1, (pb ω).1],
      by simp [b, (pc ω).1], (ha' ω).1, (hb' ω).1, (ha' ω).2, (hb' ω).2, fun t ↦ ?_⟩
    unfold H a b
    ring
  · have hm := (martingale_at_scaled_time ((hxa.add hyb).sub hzc) he).smul (D ^ 2 / 2)
    refine hm.congr (fun t ↦ ((hu.stronglyMeasurable t).mul
      (hv.stronglyMeasurable t)).sub (hp.stronglyAdapted t)) ?_
    intro t
    filter_upwards [heq] with ω hω
    simp only [U, V, H, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply, ← hω]
    ring

end NonlinearVRJP
