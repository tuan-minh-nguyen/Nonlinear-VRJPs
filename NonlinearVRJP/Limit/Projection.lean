/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Ring

/-!
# Linear combinations of martingales stopped at deterministic times

For Theorem 1.3 (`paper/main.tex`, lines 2286–2292), we consider a finite
family of square integrable martingales. For each pair we stop the compensator
of their product at the earlier of the two times. Summing over pairs, we
obtain the compensator of the square of an arbitrary linear combination.
-/

public section

open MeasureTheory Filter
open scoped NNReal

namespace NonlinearVRJP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {𝒢 : Filtration ℝ≥0 mΩ} {X Y A : ℝ≥0 → Ω → ℝ}

private lemma martingale_min_time (hx : Martingale X 𝒢 P) (a : ℝ≥0) :
    Martingale (fun t ↦ X (min t a)) 𝒢 P := by
  refine ⟨fun t ↦ (hx.stronglyMeasurable _).mono (𝒢.mono (min_le_left t a)), ?_⟩
  intro s t hst
  dsimp only
  rcases le_total s a with hs | hs
  · rw [min_eq_left hs]
    exact hx.condExp_ae_eq (le_min hst hs)
  · rw [min_eq_right hs, min_eq_right (hs.trans hst)]
    rw [condExp_of_stronglyMeasurable (𝒢.le s)
      ((hx.stronglyMeasurable a).mono (𝒢.mono hs)) (hx.integrable a)]

/-- We multiply the increments after time a by a random variable known at a. -/
private lemma martingale_mul_after {a : ℝ≥0} {U : Ω → ℝ}
    (hu : StronglyMeasurable[𝒢 a] U) (hu₂ : MemLp U 2 P) (hy : Martingale Y 𝒢 P)
    (hy₂ : ∀ t, MemLp (Y t) 2 P) :
    Martingale (fun t ↦ U * (Y t - Y (min t a))) 𝒢 P := by
  let Z := fun t ↦ Y t - Y (min t a)
  have hz : Martingale Z 𝒢 P := hy.sub (martingale_min_time hy a)
  have hz₀ (t : ℝ≥0) (ht : t ≤ a) : Z t = 0 := by simp [Z, min_eq_left ht]
  have hcond (s t : ℝ≥0) (hs : a ≤ s) (hst : s ≤ t) :
      P[U * Z t | 𝒢 s] =ᵐ[P] U * Z s := by
    have hint : Integrable (U * Z t) P := hu₂.integrable_mul ((hy₂ t).sub (hy₂ _))
    exact (condExp_mul_of_stronglyMeasurable_left (hu.mono (𝒢.mono hs))
      hint (hz.integrable t)).trans (EventuallyEq.rfl.mul (hz.condExp_ae_eq hst))
  change Martingale (fun t ↦ U * Z t) 𝒢 P
  constructor
  · intro t
    dsimp only
    rcases le_total t a with ht | ht
    · rw [hz₀ t ht, mul_zero]
      exact stronglyMeasurable_zero
    exact (hu.mono (𝒢.mono ht)).mul (hz.stronglyMeasurable t)
  · intro s t hst
    dsimp only
    rcases le_total a s with hs | hs
    · exact hcond s t hs hst
    rw [hz₀ s hs, mul_zero]
    rcases le_total t a with ht | ht
    · rw [hz₀ t ht, mul_zero, condExp_zero]
    refine (condExp_condExp_of_le (𝒢.mono hs) (𝒢.le a)).symm.trans ?_
    refine (condExp_congr_ae (hcond a t le_rfl ht)).trans ?_
    rw [hz₀ a le_rfl, mul_zero, condExp_zero]

private lemma martingale_stop_left (hx : Martingale X 𝒢 P) (hy : Martingale Y 𝒢 P)
    (hxy : Martingale (fun t ω ↦ X t ω * Y t ω - A t ω) 𝒢 P)
    (hx₂ : ∀ t, MemLp (X t) 2 P) (hy₂ : ∀ t, MemLp (Y t) 2 P) (a : ℝ≥0) :
    Martingale (fun t ω ↦ X (min t a) ω * Y t ω - A (min t a) ω) 𝒢 P := by
  have hm := (martingale_min_time hxy a).add
    (martingale_mul_after (hx.stronglyMeasurable a) (hx₂ a) hy hy₂)
  convert hm using 1
  funext t ω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  rcases le_total t a with ht | ht
  · rw [min_eq_left ht]; ring
  · rw [min_eq_right ht]; ring

private lemma martingale_stop_pair (hx : Martingale X 𝒢 P) (hy : Martingale Y 𝒢 P)
    (hxy : Martingale (fun t ω ↦ X t ω * Y t ω - A t ω) 𝒢 P)
    (hx₂ : ∀ t, MemLp (X t) 2 P) (hy₂ : ∀ t, MemLp (Y t) 2 P) (a b : ℝ≥0) :
    Martingale (fun t ω ↦ X (min t a) ω * Y (min t b) ω - A (min t (min a b)) ω) 𝒢 P := by
  have he := martingale_stop_left hx hy hxy hx₂ hy₂ a
  have hf : Martingale (fun t ω ↦ Y t ω * X (min t a) ω - A (min t a) ω) 𝒢 P := by
    simpa only [mul_comm] using he
  have hg := martingale_stop_left hy (martingale_min_time hx a)
    (A := fun t ↦ A (min t a)) hf hy₂ (fun _ ↦ hx₂ _) b
  simpa only [mul_comm, min_assoc, min_comm b a] using hg

omit [IsFiniteMeasure P] in
private lemma martingale_sum {ι : Type*} (s : Finset ι) (Z : ι → ℝ≥0 → Ω → ℝ)
    (hz : ∀ i, Martingale (Z i) 𝒢 P) :
    Martingale (fun t ω ↦ ∑ i ∈ s, Z i t ω) 𝒢 P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact martingale_zero ℝ 𝒢 P
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hz i).add ih

/-- For each index we choose a deterministic stopping time and a weight.
The same martingale may occur at several indices. -/
theorem martingale_stopped_projection {ι : Type*} [Fintype ι]
    {M : ι → ℝ≥0 → Ω → ℝ} {H : ι → ι → ℝ≥0 → Ω → ℝ}
    (hM : ∀ i, Martingale (M i) 𝒢 P)
    (hH : ∀ i j, Martingale (fun t ω ↦ M i t ω * M j t ω - H i j t ω) 𝒢 P)
    (h₂ : ∀ i t, MemLp (M i t) 2 P) (τ : ι → ℝ≥0) (w : ι → ℝ) :
    Martingale (fun t ω ↦ ∑ i, w i * M i (min t (τ i)) ω) 𝒢 P ∧
    Martingale (fun t ω ↦ (∑ i, w i * M i (min t (τ i)) ω) ^ 2 -
      ∑ i, ∑ j, (w i * w j) * H i j (min t (min (τ i) (τ j))) ω) 𝒢 P := by
  constructor
  · exact martingale_sum Finset.univ (fun i t ω ↦ w i * M i (min t (τ i)) ω)
      (fun i ↦ (martingale_min_time (hM i) (τ i)).smul (w i))
  let Z := fun i j t ω ↦ (w i * w j) *
    (M i (min t (τ i)) ω * M j (min t (τ j)) ω - H i j (min t (min (τ i) (τ j))) ω)
  have hz (i j : ι) : Martingale (Z i j) 𝒢 P :=
    (martingale_stop_pair (hM i) (hM j) (hH i j) (h₂ i) (h₂ j) (τ i) (τ j)).smul (w i * w j)
  have hs := martingale_sum Finset.univ (fun i t ω ↦ ∑ j, Z i j t ω)
    (fun i ↦ martingale_sum Finset.univ (Z i) (hz i))
  convert hs using 1
  funext t ω
  simp only [sq, Finset.sum_mul_sum, Z, mul_sub, Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end NonlinearVRJP
