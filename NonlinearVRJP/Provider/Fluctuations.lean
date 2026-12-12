/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Limit.Transformed
public import NonlinearVRJP.Limit.PathRecovery
public import NonlinearVRJP.Limit.Completion
public import NonlinearVRJP.Limit.Skorokhod

/-!
# Continuous versions and limiting laws of both fluctuation processes

For `paper/main.tex`, lines 153–166 and 2286–2307, we construct continuous
versions on the original clock space, as well as a probability measure on
continuous paths for the limiting Gaussian process. We keep the transformation
of the Gaussian paths explicit. We also verify convergence in the Skorokhod
J₁ topology by the continuous inclusion.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

variable {V Ω : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
  {G : SimpleGraph V} [G.LocallyFinite] [DecidableRel G.Adj]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : ℝ} {ϑ : V → ℝ}

/-- We work with the positive scales n + 1. Both paths agree with the
respective local time formulas simultaneously at every time, almost surely.
We construct the law of the centred Gaussian process on the full interval. -/
theorem Provider.exists_continuous_fluctuation_limit (hconn : G.Connected) (hϑ : ∀ v, 0 < ϑ v)
    (hα : 1 < α) (ρ : V) {y : ℝ → V → ℝ} (hy : Provider.IsOdeSolution ϑ α y)
    (χ : ℕ → G.Dart → ℕ → Ω → ℝ)
    (hind : ∀ n, iIndepFun (fun q : G.Dart × ℕ ↦ χ n q.1 q.2) P)
    (hlaw : ∀ n e k, HasLaw (χ n e k) (expMeasure 1) P)
    {T : ℝ≥0} (hT : 0 < T) :
    let g := neighborSet_nonempty_of_connected hconn
    let N := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)
    let r := fun n ↦ N n ^ ((α + 1) / 2)
    let x := fun n ω (t : ℝ) v ↦ localTime g (fun u ↦ u ^ α) (fun j ↦ N n * ϑ j)
      ρ (fun e k ↦ χ (n+1) e k ω) v (N n * t) / N n
    let Z := fun n ω t ↦ fluctuationDifference α (r n) ρ (x n ω t) ϑ
    let R := fun s ↦ effectiveResistance G (fun v ↦ y s v ^ α)
    let E := C(Icc (0 : ℝ) (T : ℝ), V → ℝ)
    ∃ (U W : ℕ → Ω → E) (Q : Measure E) (_ : IsProbabilityMeasure Q) (F : E → E),
      (∀ᵐ ω ∂P, ∀ n t, U n ω t = Z n ω t ∧
        W n ω t = fun v ↦ r n * (x n ω t v - y t v)) ∧
      IsGaussianProcess (fun t (z : C(Icc (0 : ℝ) (T : ℝ), V → ℝ)) ↦ z t) Q ∧
      (∀ᵐ z ∂Q, ∀ t, z t ρ = 0) ∧
      (∀ t i, (∫ z, z t i ∂Q) = 0) ∧
      (∀ t u i j, (∫ z, z t i * z u j ∂Q) = ∫ s in (0 : ℝ)..min (t : ℝ) (u : ℝ),
        (R s i ρ + R s j ρ - R s i j) / ∑ v, y s v ^ α) ∧
      Continuous F ∧
      (∀ z t v, F z t v = -(y t v ^ α) *
        (z t v - (∑ u, y t u ^ α * z t u) / ∑ u, y t u ^ α)) ∧
      TendstoInDistribution U atTop id (fun _ ↦ P) Q ∧
      TendstoInDistribution W atTop F (fun _ ↦ P) Q ∧
      TendstoInDistribution (fun n ↦ SkorokhodPath.ofContinuous ∘ W n) atTop
        (SkorokhodPath.ofContinuous ∘ F) (fun _ ↦ P) Q := by
  intro g N r x Z R E
  let χ' : ℕ → G.Dart → ℕ → NullMeasurableSpace Ω P → ℝ := χ
  have hc (n : ℕ) := clock_law_completion (hind n) (fun q ↦ hlaw n q.1 q.2)
  have hi (n : ℕ) : iIndepFun (fun q : G.Dart × ℕ ↦ χ' n q.1 q.2) P.completion := (hc n).1
  have hl (n : ℕ) (e : G.Dart) (k : ℕ) : HasLaw (χ' n e k) (expMeasure 1) P.completion :=
    (hc n).2 (e, k)
  obtain ⟨U, W, hu, hw, he⟩ :=
    exists_continuous_fluctuation_paths hconn hϑ hα ρ hy χ' hi hl T
  obtain ⟨Q, hQ, hG, hpin, hz, hcov, hd⟩ :=
    exists_gaussian_limit_transformed hconn hϑ hα ρ hy χ' hi hl hT hu
      (he.mono fun _ h n t ↦ (h n t).1)
  obtain ⟨F, hF, heq, hW⟩ :=
    tendstoInDistribution_localTime_paths_of_transformed hconn hϑ hα ρ hy χ' hi hl hT hw hd he
  have hU' := tendstoInDistribution_of_completion (P := P) U hd
  have hW' := tendstoInDistribution_of_completion (P := P) W hW
  exact ⟨U, W, Q, hQ, F, he, hG, hpin, hz, hcov, hF, heq, hU', hW',
    SkorokhodPath.tendstoInDistribution_ofContinuous hW'⟩

end NonlinearVRJP
