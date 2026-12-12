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
Raimond and Tarrès, Theorem 2.1.1) to Z = M + R − z for a constant z.
Here M and R start at zero, so we have the decomposition in line 616
with Ψ identically zero. Condition (i) holds at every time. We require
continuous paths for R and the jump bound, and square integrability at
each time for M, as proved for the pairs of vertices in Section 5.
In this special case we have two stronger bounds. On each compact
time interval we bound M and B by a deterministic constant almost
surely. We also bound each squared jump by σ at every earlier time
on the same path, in addition to the conditional estimate.
The probability-zero conclusion of Proposition 4.1 is separate.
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
  martingale : Martingale M ℱ P
  squareIntegrable : ∀ t, MemLp (M t) 2 P
  paths : ∀ᵐ ω ∂P, M 0 ω = 0 ∧ IsCadlag (fun t ↦ M t ω)
  adapted : StronglyAdapted ℱ R
  variation : ∀ᵐ ω ∂P, R 0 ω = 0 ∧ Continuous (fun t ↦ R t ω) ∧
    ∀ t, BoundedVariationOn (fun s ↦ R s ω) (Icc 0 t)
  predictable : IsStronglyPredictable ℱ B
  increasing : ∀ ω, B 0 ω = 0 ∧ Continuous (fun t ↦ B t ω) ∧ Monotone (fun t ↦ B t ω)
  square : Martingale (fun t ω ↦ M t ω ^ 2 - B t ω) ℱ P
  scale : Continuous α ∧ StrictAnti α ∧ (∀ t, 0 < α t) ∧ Tendsto α atTop (𝓝 0)
  timeChange : Continuous τ ∧ Monotone τ ∧ (∀ t, t < τ t) ∧
    ∀ t, Tendsto (fun n : ℕ ↦ τ^[n] t) atTop atTop
  bracket : ∀ᵐ ω ∂P, ω ∈ Γ → ∃ L : ℝ, Tendsto (fun t ↦ B t ω) atTop (𝓝 L) ∧
    ((fun t ↦ α t ^ 2 - α (τ t) ^ 2) =O[atTop] (fun t ↦ B (τ t) ω - B t ω)) ∧
    ((fun t ↦ L - B t ω) =O[atTop] (fun t ↦ α t ^ 2))
  tail : ∀ᵐ ω ∂P, ω ∈ Γ →
    (∀ᶠ t in atTop, BoundedVariationOn (fun s ↦ R s ω) (Ioi t)) ∧
    (fun t ↦ (eVariationOn (fun s ↦ R s ω) (Ioi t)).toReal) =o[atTop] α ∧
    (fun t ↦ σ t ω) =o[atTop] (fun t ↦ α t ^ 2)
  bound : StronglyAdapted ℱ σ ∧ (∀ t ω, 0 ≤ σ t ω) ∧
    ∀ᵐ ω ∂P, Continuous (fun t ↦ σ t ω)
  jump : ∀ (t : ℝ≥0) (T : Ω → WithTop ℝ≥0), IsStoppingTime ℱ T →
    (∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ T ω) →
    let A := {ω | T ω < ⊤}
    let d := fun ω ↦ jumpAt (fun u ↦ M u.toNNReal ω) ((T ω).untopD 0 : ℝ≥0)
    ∀ᵐ ω ∂P, P[A.indicator (fun x ↦ d x ^ 2) | ℱ t] ω ≤
      σ t ω * P[A.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] ω
  compact : ∀ T : ℝ≥0, ∃ K ≥ 0, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → |M t ω| ≤ K ∧ |B t ω| ≤ K
  jumpBound : ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → |jumpAt (fun u ↦ M u.toNNReal ω) t| ^ 2 ≤ σ s ω

/-- The centred process is adapted and càdlàg. Its increments from
zero equal the sum of M and R. -/
theorem ZeroDriftConditions.centred {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Γ : Set Ω} {M R B σ : ℝ≥0 → Ω → ℝ}
    {α : ℝ≥0 → ℝ} {τ : ℝ≥0 → ℝ≥0}
    (h : ZeroDriftConditions P ℱ Γ M R B σ α τ) (z : ℝ) :
    let Z := fun t ω ↦ M t ω + R t ω - z
    StronglyAdapted ℱ Z ∧ ∀ᵐ ω ∂P, IsCadlag (fun t ↦ Z t ω) ∧
      ∀ t, Z t ω - Z 0 ω = M t ω + R t ω := by
  intro Z
  refine ⟨fun t ↦ ((h.martingale.stronglyMeasurable t).add (h.adapted t)).sub
    stronglyMeasurable_const, ?_⟩
  filter_upwards [h.paths, h.variation] with ω hM hR
  refine ⟨(hM.2.add hR.2.1.isCadlag).sub IsCadlag.const, ?_⟩
  intro t
  simp [Z, hM.1, hR.1]

end NonlinearVRJP
