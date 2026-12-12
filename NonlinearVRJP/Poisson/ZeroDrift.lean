/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.JumpStopping
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# The hypotheses of the non-convergence theorem when Ψ vanishes

We specialise Proposition 4.1 (`paper/main.tex`, lines 612–658, citing
Raimond and Tarrès, Theorem 2.1.1) to zero drift. We allow a random
initial value measurable at time zero, càdlàg paths for R, and a jump
estimate of order α². We work with locally square-integrable martingales with
continuous predictable bracket. We require the conditional jump estimate
almost surely on Γ. We need no regularity of the scale beyond
positivity and convergence to zero.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace NonlinearVRJP

open Asymptotics Topology
open scoped NNReal

/-- The hypotheses on the event Γ in the case of zero drift Ψ.
B denotes the predictable quadratic variation and σ the upper bound
in the conditional second moment estimate. All processes are indexed
by nonnegative time. We extend M by its initial value to the left of zero
when writing the jump. -/
structure ZeroDriftConditions {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : Filtration ℝ≥0 mΩ) (Γ : Set Ω) (M R B σ : ℝ≥0 → Ω → ℝ)
    (α : ℝ≥0 → ℝ) (τ : ℝ≥0 → ℝ≥0) : Prop where
  complete : ℱ.IsComplete P
  rightContinuous : ℱ.IsRightContinuous
  event : MeasurableSet[⨆ t, ℱ t] Γ
  adaptedM : StronglyAdapted ℱ M
  paths : ∀ᵐ ω ∂P, M 0 ω = 0 ∧ IsCadlag (fun t ↦ M t ω)
  adapted : StronglyAdapted ℱ R
  variation : ∀ᵐ ω ∂P, R 0 ω = 0 ∧ IsCadlag (fun t ↦ R t ω) ∧
    ∀ t, BoundedVariationOn (fun s ↦ R s ω) (Icc 0 t)
  predictable : IsStronglyPredictable ℱ B
  increasing : ∀ ω, B 0 ω = 0 ∧ Continuous (fun t ↦ B t ω) ∧ Monotone (fun t ↦ B t ω)
  /-- We stop M and its compensated square at the same localising times. -/
  localization : ∃ L : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime ℱ (L n)) ∧
    (∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ᶠ n in atTop, ↑T ≤ L n ω) ∧
    ∀ n, Martingale (stoppedProcess M (L n)) ℱ P ∧
      (∀ t, MemLp (stoppedProcess M (L n) t) 2 P) ∧
      Martingale (stoppedProcess (fun t ω ↦ M t ω ^ 2 - B t ω) (L n)) ℱ P
  scale : (∀ t, 0 < α t) ∧ Tendsto α atTop (𝓝 0)
  timeChange : (∀ t > 0, t < τ t) ∧
    ∀ t > 0, Tendsto (fun n : ℕ ↦ τ^[n] t) atTop atTop
  bracket : ∀ᵐ ω ∂P, ω ∈ Γ → ∃ L : ℝ, Tendsto (fun t ↦ B t ω) atTop (𝓝 L) ∧
    ((fun t ↦ α t ^ 2 - α (τ t) ^ 2) =O[atTop] (fun t ↦ B (τ t) ω - B t ω)) ∧
    ((fun t ↦ L - B t ω) =O[atTop] (fun t ↦ α t ^ 2))
  tail : ∀ᵐ ω ∂P, ω ∈ Γ →
    (∀ᶠ t in atTop, BoundedVariationOn (fun s ↦ R s ω) (Ioi t)) ∧
    (fun t ↦ (eVariationOn (fun s ↦ R s ω) (Ioi t)).toReal) =o[atTop] α ∧
    (fun t ↦ σ t ω) =O[atTop] (fun t ↦ α t ^ 2)
  bound : StronglyAdapted ℱ σ
  jump : ∀ (t : ℝ≥0) (T : Ω → WithTop ℝ≥0), IsStoppingTime ℱ T →
    (∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ T ω) →
    let A := {ω | T ω < ⊤}
    let d := fun ω ↦ jumpAt (fun u ↦ M u.toNNReal ω) ((T ω).untopD 0 : ℝ≥0)
    ∀ᵐ ω ∂P, ω ∈ Γ → P[A.indicator (fun x ↦ d x ^ 2) | ℱ t] ω ≤
      σ t ω * P[A.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] ω

/-- For a square-integrable martingale with bracket B we may take all
the localising times equal to infinity. -/
theorem localization_of_martingale {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {M B : ℝ≥0 → Ω → ℝ}
    (hm : Martingale M ℱ P) (h2 : ∀ t, MemLp (M t) 2 P)
    (hb : Martingale (fun t ω ↦ M t ω ^ 2 - B t ω) ℱ P) :
    ∃ L : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime ℱ (L n)) ∧
      (∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ᶠ n in atTop, ↑T ≤ L n ω) ∧
      ∀ n, Martingale (stoppedProcess M (L n)) ℱ P ∧
        (∀ t, MemLp (stoppedProcess M (L n) t) 2 P) ∧
        Martingale (stoppedProcess (fun t ω ↦ M t ω ^ 2 - B t ω) (L n)) ℱ P := by
  refine ⟨fun _ _ ↦ ⊤, ?_, Eventually.of_forall fun _ _ ↦ Eventually.of_forall
    fun _ ↦ le_top, fun _ ↦ ?_⟩
  · intro n t
    simp
  simp only [stoppedProcess_const_top]
  exact ⟨hm, h2, hb⟩

/-- The centred process is adapted and càdlàg. Its increments from
zero equal the sum of M and R. -/
theorem ZeroDriftConditions.centred {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Γ : Set Ω} {M R B σ : ℝ≥0 → Ω → ℝ}
    {α : ℝ≥0 → ℝ} {τ : ℝ≥0 → ℝ≥0}
    (h : ZeroDriftConditions P ℱ Γ M R B σ α τ) {z : Ω → ℝ}
    (hz : Measurable[ℱ 0] z) :
    let Z := fun t ω ↦ M t ω + R t ω - z ω
    StronglyAdapted ℱ Z ∧ ∀ᵐ ω ∂P, IsCadlag (fun t ↦ Z t ω) ∧
      ∀ t, Z t ω - Z 0 ω = M t ω + R t ω := by
  intro Z
  refine ⟨fun t ↦ ((h.adaptedM t).add (h.adapted t)).sub
    (hz.stronglyMeasurable.mono (ℱ.mono (show (0 : ℝ≥0) ≤ t from bot_le))), ?_⟩
  filter_upwards [h.paths, h.variation] with ω hM hR
  refine ⟨(hM.2.add hR.2.1).sub IsCadlag.const, ?_⟩
  intro t
  simp [Z, hM.1, hR.1]

end NonlinearVRJP
