/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.PathFiltration
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Removing the stopping at successive jump numbers

For Proposition 5.1(a) (`paper/main.tex`, lines 882–888) we test increments
on events of the observed past. We first telescope over finitely many
jumps. Non-explosion and a uniform bound on compact time intervals allow
us to pass to the limit.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace NonlinearVRJP

open scoped NNReal Topology

variable {Ω V : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem integral_limit_zero {f : ℕ → Ω → ℝ} {z : Ω → ℝ} {C : ℝ}
    (hz : ∀ ω, f 0 ω = 0)
    (hi : ∀ n, Integrable (fun ω ↦ f (n+1) ω - f n ω) P ∧
      (∫ ω, f (n+1) ω - f n ω ∂P) = 0)
    (hb : ∀ᵐ ω ∂P, ∀ n, |f n ω| ≤ C)
    (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, f n ω = z ω) : (∫ ω, z ω ∂P) = 0 := by
  have h (n : ℕ) : Integrable (f n) P ∧ (∫ ω, f n ω ∂P) = 0 := by
    induction n with
    | zero => simp [show f 0 = fun _ ↦ (0 : ℝ) from funext hz]
    | succ n ih =>
      have hfi : Integrable (f (n+1)) P := by
        simpa only [Pi.add_def, sub_add_cancel] using (hi n).1.add ih.1
      have hh := (hi n).2
      rw [integral_sub hfi ih.1, ih.2, sub_zero] at hh
      exact ⟨hfi, hh⟩
  have ht : Tendsto (fun n ↦ ∫ ω, f n ω ∂P) atTop (𝓝 (∫ ω, z ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun n ↦ (h n).1.aestronglyMeasurable) (integrable_const _) ?_ ?_
    · exact fun n ↦ hb.mono fun ω hω ↦ by rw [Real.norm_eq_abs]; exact hω n
    · exact he.mono fun _ hω ↦ tendsto_const_nhds.congr' (hω.mono fun _ h' ↦ h'.symm)
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr (fun n ↦ (h n).2.symm))

variable [MeasurableSpace V] [P.IsComplete] {X : Ω → ℝ → V}
  (hX : ∀ t : ℝ≥0, Measurable (fun ω (u : Icc (0 : ℝ) t) ↦ X ω u.val))

local notation "ℱ" => positionFiltration P X hX

/-- To prove the martingale property in the completed filtration it suffices
to centre the extra increment contributed by each holding interval. -/
theorem martingale_of_stopped_increments {τ : Ω → ℕ → ℝ} {Z : Ω → ℝ → ℝ}
    (hτ₀ : ∀ ω, τ ω 0 = 0)
    (hτ : ∀ᵐ ω ∂P, (∀ n, 0 ≤ τ ω n) ∧ Tendsto (τ ω) atTop atTop)
    (hZ : ∀ t : ℝ≥0, AEStronglyMeasurable[ℱ t] (fun ω ↦ Z ω t) P)
    (hb : ∀ T : ℝ≥0, ∃ C ≥ 0, ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T, |Z ω t| ≤ C)
    (hstep : ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ A : Set Ω,
      MeasurableSet[MeasurableSpace.comap (fun ω (u : Icc (0 : ℝ) s) ↦ X ω u.val)
        inferInstance] A → ∀ n : ℕ,
      let D := A.indicator (fun ω ↦
        (Z ω (min t (τ ω (n+1))) - Z ω (min s (τ ω (n+1)))) -
        (Z ω (min t (τ ω n)) - Z ω (min s (τ ω n))))
      Integrable D P ∧ (∫ ω, D ω ∂P) = 0) :
    Martingale (fun t : ℝ≥0 ↦ fun ω ↦ Z ω t) ℱ P := by
  have hm : StronglyAdapted ℱ (fun t : ℝ≥0 ↦ fun ω ↦ Z ω t) := by
    intro t
    apply Measurable.stronglyMeasurable
    intro B hB
    refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P)
      ((hZ t).stronglyMeasurable_mk.measurable hB) ?_
    filter_upwards [(hZ t).ae_eq_mk] with ω he
    exact iff_of_eq (congrArg (fun x ↦ x ∈ B) he)
  have hi (t : ℝ≥0) : Integrable (fun ω ↦ Z ω t) P := by
    obtain ⟨C, -, hc⟩ := hb t
    refine Integrable.of_bound ((hm t).mono ((ℱ).le t)).aestronglyMeasurable C ?_
    exact hc.mono fun ω hω ↦ by rw [Real.norm_eq_abs]; exact hω t ⟨t.2, le_rfl⟩
  refine ⟨hm, ?_⟩
  intro s t hst
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq ((ℱ).le s) (hi t)
    (fun _ _ _ ↦ (hi s).integrableOn) ?_ (hZ s)
  intro A hA _
  obtain ⟨B, hB, he⟩ := exists_position_event P X hX hA
  have hB' : MeasurableSet B := measurable_iff_comap_le.mp (hX s) _ hB
  let f := fun n ↦ B.indicator (fun ω ↦ Z ω (min t.val (τ ω n)) - Z ω (min s.val (τ ω n)))
  let z := B.indicator (fun ω ↦ Z ω t - Z ω s)
  obtain ⟨C, hC, hc⟩ := hb t
  have heq : (∫ ω, z ω ∂P) = 0 := by
    refine integral_limit_zero (f := f) (C := C+C) ?_ ?_ ?_ ?_
    · intro ω
      by_cases hω : ω ∈ B <;> simp [f, hω, hτ₀]
    · intro n
      have h := hstep s t s.2 hst B hB n
      simpa only [f, Set.indicator_sub] using! h
    · filter_upwards [hτ, hc] with ω hω hbound
      intro n
      by_cases h : ω ∈ B
      · rw [show f n ω = _ from indicator_of_mem h _]
        exact (abs_sub _ _).trans (add_le_add
          (hbound _ ⟨le_min t.2 (hω.1 n), min_le_left _ _⟩)
          (hbound _ ⟨le_min s.2 (hω.1 n), (min_le_left _ _).trans hst⟩))
      · rw [show f n ω = 0 from indicator_of_notMem h _, abs_zero]
        exact add_nonneg hC hC
    · filter_upwards [hτ] with ω hω
      filter_upwards [hω.2.eventually (eventually_ge_atTop (t : ℝ))] with n hn
      by_cases hh : ω ∈ B <;> simp [f, z, hh, min_eq_left hn,
        min_eq_left ((show (s : ℝ) ≤ t from hst).trans hn)]
  unfold z at heq
  rw [integral_indicator hB', integral_sub (hi t).integrableOn (hi s).integrableOn,
    sub_eq_zero] at heq
  rw [Measure.restrict_congr_set he]
  exact heq.symm

end NonlinearVRJP
