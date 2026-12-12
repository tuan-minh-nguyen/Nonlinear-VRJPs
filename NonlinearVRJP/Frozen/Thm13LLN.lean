/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.Defs
import NonlinearVRJP.Provider.LocalTimeLLN
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# FROZEN anchor: Theorem 1.3, law of large numbers (gff:lln)

Source: `paper/main.tex`, lines 153–164. Approved by the author on 2026-12-12
(`lean-proposed-statements-v1`). Proved by
`NonlinearVRJP.Provider.tendsto_rescaled_localTime` using the clock sums and the
Poisson equation. Registered in `frozen/manifest.json`.
-/

public section

noncomputable section

open SimpleGraph MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- **Theorem 1.3, (gff:lln)** (paper, lines 153–164). -/
theorem tendsto_rescaled_localTime [Fintype V] [Nontrivial V] (hconn : G.Connected)
    (ϑ : V → ℝ) (hϑ : ∀ v, 0 < ϑ v) (α : ℝ) (hα : 1 < α) (ρ : V)
    (y : ℝ → V → ℝ) (hy0 : y 0 = ϑ)
    (hy : ∀ t, 0 ≤ t → HasDerivWithinAt y (fun v ↦ y t v ^ α / ∑ u, y t u ^ α) (Set.Ici 0) t)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : ℕ → G.Dart → ℕ → Ω → ℝ)
    (hχ_indep : ∀ n, iIndepFun (fun p : G.Dart × ℕ ↦ χ n p.1 p.2) P)
    (hχ_law : ∀ n e k, HasLaw (χ n e k) (expMeasure 1) P)
    (T : ℝ) (hT : 0 < T) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P {ω | ∃ v, ∃ t ∈ Set.Icc 0 T, ε <
      |localTime (neighborSet_nonempty_of_connected hconn) (fun s ↦ s ^ α)
          (fun v ↦ (n : ℝ) * ϑ v) ρ (fun e k ↦ χ n e k ω) v (n * t) / n - y t v|})
      atTop (𝓝 0) := by exact NonlinearVRJP.Provider.tendsto_rescaled_localTime hconn ϑ hϑ α hα ρ y hy0 hy P χ hχ_indep hχ_law T hT ε hε

end NonlinearVRJP
