/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.ZeroDrift
import NonlinearVRJP.Nonconvergence.Exit
import NonlinearVRJP.Nonconvergence.Moment
import NonlinearVRJP.Nonconvergence.Optional
import Mathlib.Tactic.Linarith

/-!
# A uniform lower bound for the probability of an error

For the case Ψ = 0 of Proposition 4.1 (`paper/main.tex`, lines 612–658),
we observe the martingale at time s. On any event known at s where the
jump bound is small, we cannot predict the value at T arbitrarily well
while keeping the increment of the bracket between two prescribed bounds.
We stop first at the upper bound for the bracket, and also consider the
earlier of this time and the first exit of M from an interval about M s.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

private lemma abs_sub_clip_le {x y L e : ℝ} (hx : |x| ≤ L) (he : |x - y| ≤ e) :
    |x - max (-L) (min L y)| ≤ e := by
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  obtain ⟨he₁, he₂⟩ := abs_le.mp he
  rw [max_def, min_def]
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

/-- Uniformly in s and T, at least a fixed fraction of A must fail
one of the three bounds defining G. -/
theorem ZeroDriftConditions.exists_observation_error {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {Γ : Set Ω}
    {M R B σ : ℝ≥0 → Ω → ℝ} {α : ℝ≥0 → ℝ} {τ : ℝ≥0 → ℝ≥0}
    (h : ZeroDriftConditions P ℱ Γ M R B σ α τ) (z : ℝ) {c C : ℝ}
    (hc : 0 < c) (hC : 0 < C) :
    ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ s T : ℝ≥0, s ≤ T →
      ∀ A : Set Ω, MeasurableSet[ℱ s] A → A ⊆ {ω | σ s ω ≤ α s ^ 2} → 0 < P.real A →
      let G := {ω | c * α s ^ 2 ≤ B T ω - B s ω ∧ B T ω - B s ω < C * α s ^ 2 ∧
        |M T ω + R s ω - z| ≤ δ * α s}
      MeasurableSet G → P.real (A \ G) ≤ ε * P.real A → False := by
  let := h.complete
  let := h.rightContinuous
  obtain ⟨K, hK, F, hF, δ, hδ, ε, hε, hcontra⟩ :=
    exists_moment_contradiction (P := P) hc hC
  refine ⟨δ, hδ, ε, hε, ?_⟩
  intro s T hst A hA hsafe hpos G hG hbad
  let a := α s
  have ha : 0 < a := h.scale.2.2.1 s
  have hpath := h.paths.mono fun _ hω ↦ hω.2
  obtain ⟨S, U, hS, hU, hs, hSU, hu, hcap, hT, hexit⟩ :=
    exists_exit_stops (P := P) h.martingale.stronglyAdapted h.predictable.stronglyAdapted
      hpath (fun ω ↦ (h.increasing ω).2) hst hC hK ha
  let X := fun ω ↦ M (U ω) ω - M s ω
  let Y := fun ω ↦ M (S ω) ω - M s ω
  let D := fun ω ↦ B (S ω) ω - B s ω
  obtain ⟨-, iy, ix₂, iy₂, ibu, ibs, -, hx₂, hy₂, hxy, hfY⟩ :=
    integral_stopped_moments h.martingale h.square hpath (fun ω ↦ (h.increasing ω).2.1)
      (h.compact T) hS hU hs hSU hu hA
  have ib : Integrable (B s) P := by
    obtain ⟨L, -, hL⟩ := h.compact s
    apply (integrable_const L).mono'
      (((h.predictable.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable)
    simpa only [Real.norm_eq_abs] using hL.mono fun _ hω ↦ (hω s le_rfl).2
  have hAm := ℱ.le s _ hA
  have hupper (V : Ω → ℝ≥0) (hi : Integrable (fun ω ↦ B (V ω) ω) P)
      (hv : ∀ ω, V ω ≤ U ω) :
      (∫ ω in A, B (V ω) ω - B s ω ∂P) ≤ C * a ^ 2 * P.real A := by
    calc
      _ ≤ ∫ _ in A, C * a ^ 2 ∂P :=
        setIntegral_mono_on (hi.sub ib).integrableOn (integrable_const _).integrableOn hAm
          fun ω _ ↦ (sub_le_sub ((h.increasing ω).2.2 (hv ω)) le_rfl).trans (hcap ω)
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  let f := fun ω ↦ max (-(F * a)) (min (F * a) (z - (M s ω + R s ω)))
  have hf : Measurable[ℱ s] f := measurable_const.max (measurable_const.min
    (measurable_const.sub ((h.martingale.stronglyMeasurable s).measurable.add
      (h.adapted s).measurable)))
  have hfb : ∀ᵐ ω ∂P, |f ω| ≤ F * a := Eventually.of_forall fun _ ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self (mul_pos hF ha).le) (min_le_left _ _)⟩
  refine hcontra (a := a) (X := X) (Y := Y) (D := D) (f := f) ha hpos hG hbad
    ix₂.integrableOn iy₂.integrableOn (ibs.sub ib).integrableOn iy.integrableOn
    (hx₂.le.trans (hupper U ibu fun _ ↦ le_rfl)) (hy₂.le.trans (hupper S ibs hSU))
    ?_ (ae_restrict_of_ae hfb) ?_ ?_ ?_ (hf.mono (ℱ.le s) le_rfl) hxy (hfY f hf ⟨_, hfb⟩)
  · filter_upwards [ae_restrict_of_ae hexit, ae_restrict_of_ae h.jumpBound,
      ae_restrict_mem hAm] with ω he hj hw
    apply he.2.2
    simpa only [abs_abs, abs_of_pos ha] using
      sq_le_sq.mp ((hj s (S ω) (hs ω)).trans (show σ s ω ≤ a ^ 2 from hsafe hw))
  · exact Eventually.of_forall fun ω ↦ sub_nonneg.mpr ((h.increasing ω).2.2 (hs ω))
  · filter_upwards [ae_restrict_of_ae hexit] with ω he
    intro hg hsmall
    have heq := (hSU ω).antisymm (le_of_not_gt (fun hl ↦ (he.1 hl).not_gt hsmall))
    unfold D
    rw [heq, hT ω hg.2.1]
    exact hg.1
  · apply Eventually.of_forall
    intro ω hg hx
    apply abs_sub_clip_le hx
    unfold X
    rw [hT ω hg.2.1]
    have hh := abs_le.mp hg.2.2
    exact abs_le.mpr ⟨by linarith only [hh.1], by linarith only [hh.2]⟩

end NonlinearVRJP
