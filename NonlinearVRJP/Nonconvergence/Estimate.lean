/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.ZeroDrift
public import NonlinearVRJP.Nonconvergence.StoppedJump
import NonlinearVRJP.Nonconvergence.Exit
import NonlinearVRJP.Nonconvergence.Moment
import NonlinearVRJP.Nonconvergence.Optional
import NonlinearVRJP.Nonconvergence.Localization
import NonlinearVRJP.Nonconvergence.StoppedPath
import Mathlib.Tactic.Linarith

/-!
# A uniform lower bound for the probability of an error

For the case Ψ = 0 of Proposition 4.1 (`paper/main.tex`, lines 612–658),
we observe the martingale at time s. On any event known at s where the
jump bound is small, we cannot predict the value at T arbitrarily well
while keeping the increment of the bracket between two prescribed bounds.
We stop first at the upper bound for the bracket, and also consider the
earlier of this time and the first exit of M from an interval about M s.
We first localise the martingale and discard at most half of the permitted
error probability on paths where the localising time precedes T.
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
    (h : ZeroDriftConditions P ℱ Γ M R B σ α τ) {z : Ω → ℝ}
    (hz : Measurable[ℱ 0] z) {a : ℝ≥0 → ℝ} (ha₀ : ∀ s, 0 < a s) {c C : ℝ}
    (hc : 0 < c) (hC : 0 < C) :
    ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ s T : ℝ≥0, s ≤ T →
      ∀ A : Set Ω, MeasurableSet[ℱ s] A →
        A ⊆ observationSupport P (ℱ s) Γ ∩ {ω | σ s ω ≤ a s ^ 2} → 0 < P.real A →
      let G := {ω | c * a s ^ 2 ≤ B T ω - B s ω ∧ B T ω - B s ω < C * a s ^ 2 ∧
        |M T ω + R s ω - z ω| ≤ δ * a s}
      MeasurableSet G → P.real (A \ G) ≤ ε * P.real A → False := by
  let := h.complete
  let := h.rightContinuous
  obtain ⟨K, hK, F, hF, δ, hδ, ε, hε, hcontra⟩ :=
    exists_moment_contradiction (P := P) hc hC
  refine ⟨δ, hδ, ε / 2, half_pos hε, ?_⟩
  intro s T hst A hA hsafe hpos G hG hbad
  let a := a s
  have ha : 0 < a := ha₀ s
  obtain ⟨L, hL, hl, hloc⟩ := h.localization
  have hme (n : ℕ) (u : ℝ≥0) := ℱ.le u _ ((hL n).measurableSet_ge u)
  obtain ⟨n, hbad'⟩ := exists_localizing_index hme hl T hε hpos hbad
  let W := stoppedProcess M (L n)
  let V := stoppedProcess B (L n)
  obtain ⟨hm, h2, hsq⟩ := hloc n
  have hm' : Martingale (fun t ω ↦ W t ω ^ 2 - V t ω) ℱ P := hsq
  have hv : StronglyAdapted ℱ V := by
    intro t
    have hu := ((hm.stronglyMeasurable t).measurable.pow_const 2).stronglyMeasurable
    have he : V t = fun ω ↦ W t ω ^ 2 - (W t ω ^ 2 - V t ω) := by
      funext ω
      rw [sub_sub_cancel]
    rw [he]
    exact hu.sub (hm'.stronglyMeasurable t)
  have hvpath (ω) : Continuous (fun t ↦ V t ω) ∧ Monotone (fun t ↦ V t ω) := by
    obtain ⟨_, hc', hm''⟩ := h.increasing ω
    unfold V stoppedProcess
    cases L n ω with
    | top => exact ⟨hc', hm''⟩
    | coe u =>
      have hcmin : Continuous (fun t ↦ min t u) := continuous_id.min continuous_const
      have hem : Monotone (fun t ↦ min t u) := fun _ _ h' ↦ min_le_min_right u h'
      exact ⟨hc'.comp hcmin, hm''.comp hem⟩
  have hpath := h.paths.mono fun _ hω ↦ hω.2
  have hwpath : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ W t ω) ∧
      ∀ t : ℝ≥0, |jumpAt (fun u ↦ W u.toNNReal ω) t| ≤ |jumpAt (fun u ↦ M u.toNNReal ω) t| := by
    filter_upwards [hpath] with ω hω
    unfold W stoppedProcess
    cases L n ω with
    | top => exact ⟨hω, fun _ ↦ le_rfl⟩
    | coe u =>
      exact ⟨isCadlag_min_time hω u, abs_jumpAt_min_time_le hω u⟩
  have hw := hwpath.mono fun _ h' ↦ h'.1
  obtain ⟨S, U, hS, hU, hs, hSU, hu, hcap, hT, hexit⟩ :=
    exists_exit_stops (P := P) hm.stronglyAdapted hv hw hvpath hst hC hK ha
  let X := fun ω ↦ W (U ω) ω - W s ω
  let Y := fun ω ↦ W (S ω) ω - W s ω
  let D := fun ω ↦ V (S ω) ω - V s ω
  obtain ⟨-, iy, ix₂, iy₂, ibu, ibs, -, hx₂, hy₂, hxy, hfY⟩ :=
    integral_stopped_moments hm hm' hw (fun ω ↦ (hvpath ω).1) h2 hS hU hs hSU hu hA
  have ib : Integrable (V s) P := by
    simpa only [W, sub_sub_cancel] using (h2 s).integrable_sq.sub' (hm'.integrable s)
  have hΓ : MeasurableSet Γ := (show (⨆ j, ℱ j) ≤ mΩ from iSup_le ℱ.le) _ h.event
  have hjump := ae_sq_jump_le_of_condExp hΓ h.adaptedM hpath
    (h.bound s).measurable (h.jump s) hS hs
  have hAm := ℱ.le s _ hA
  have hupper (J : Ω → ℝ≥0) (hi : Integrable (fun ω ↦ V (J ω) ω) P)
      (hv : ∀ ω, J ω ≤ U ω) :
      (∫ ω in A, V (J ω) ω - V s ω ∂P) ≤ C * a ^ 2 * P.real A := by
    calc
      _ ≤ ∫ _ in A, C * a ^ 2 ∂P :=
        setIntegral_mono_on (hi.sub ib).integrableOn (integrable_const _).integrableOn hAm
          fun ω _ ↦ (sub_le_sub ((hvpath ω).2 (hv ω)) le_rfl).trans (hcap ω)
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  let f := fun ω ↦ max (-(F * a)) (min (F * a) (z ω - (W s ω + R s ω)))
  have hf : Measurable[ℱ s] f := measurable_const.max (measurable_const.min
    ((hz.mono (ℱ.mono (show (0 : ℝ≥0) ≤ s from bot_le)) le_rfl).sub
      ((hm.stronglyMeasurable s).measurable.add
      (h.adapted s).measurable)))
  have hfb : ∀ᵐ ω ∂P, |f ω| ≤ F * a := Eventually.of_forall fun _ ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self (mul_pos hF ha).le) (min_le_left _ _)⟩
  let E := G ∩ {ω | (T : WithTop ℝ≥0) ≤ L n ω}
  have hE : MeasurableSet E := hG.inter (hme n T)
  have hgood (ω) (he : ω ∈ E) :
      c * a ^ 2 ≤ V T ω - V s ω ∧ V T ω - V s ω < C * a ^ 2 ∧
      |W T ω + R s ω - z ω| ≤ δ * a := by
    have ht : (T : WithTop ℝ≥0) ≤ L n ω := he.2
    have hs' := (WithTop.coe_le_coe.mpr hst).trans ht
    unfold V W
    rw [stoppedProcess_eq_of_le ht, stoppedProcess_eq_of_le hs', stoppedProcess_eq_of_le ht]
    exact he.1
  refine hcontra (a := a) (X := X) (Y := Y) (D := D) (f := f) ha hpos hE hbad'
    ix₂.integrableOn iy₂.integrableOn (ibs.sub ib).integrableOn iy.integrableOn
    (hx₂.le.trans (hupper U ibu fun _ ↦ le_rfl)) (hy₂.le.trans (hupper S ibs hSU))
    ?_ (ae_restrict_of_ae hfb) ?_ ?_ ?_ (hf.mono (ℱ.le s) le_rfl) hxy (hfY f hf ⟨_, hfb⟩)
  · filter_upwards [ae_restrict_of_ae hexit, ae_restrict_of_ae hjump,
      ae_restrict_of_ae hwpath, ae_restrict_mem hAm] with ω he hj hω hmem
    apply he.2.2
    simpa only [abs_abs, abs_of_pos ha] using
      sq_le_sq.mp ((pow_le_pow_left₀ (abs_nonneg _) (hω.2 (S ω)) 2).trans
        ((hj (hsafe hmem).1).trans (show σ s ω ≤ a ^ 2 from (hsafe hmem).2)))
  · exact Eventually.of_forall fun ω ↦ sub_nonneg.mpr ((hvpath ω).2 (hs ω))
  · filter_upwards [ae_restrict_of_ae hexit] with ω he
    intro hg hsmall
    have hg := hgood ω hg
    have heq := (hSU ω).antisymm (le_of_not_gt (fun hl ↦ (he.1 hl).not_gt hsmall))
    unfold D
    rw [heq, hT ω hg.2.1]
    exact hg.1
  · apply Eventually.of_forall
    intro ω hg hx
    have hg := hgood ω hg
    apply abs_sub_clip_le hx
    unfold X
    rw [hT ω hg.2.1]
    have hh := abs_le.mp hg.2.2
    exact abs_le.mpr ⟨by linarith only [hh.1], by linarith only [hh.2]⟩

end NonlinearVRJP
