/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.Defs
import NonlinearVRJP.Provider.FiniteRange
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
# FROZEN anchor: Theorem 1.2(a)

Source: `paper/main.tex`, lines 136–139. Approved by the author on 2026-12-12
(`lean-proposed-statements-v1`). Proved by
`NonlinearVRJP.Provider.finite_range_ae` by counting first visits and using the
independence of unused clocks. Registered in `frozen/manifest.json`.
-/

public section

noncomputable section

open SimpleGraph MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- **Theorem 1.2(a)** (paper, lines 136–139). -/
theorem finite_range_ae [Infinite V] (hconn : G.Connected)
    (hdeg : BddAbove (Set.range fun v ↦ G.degree v))
    (ℓ : V → ℝ) (hℓ : ∀ v, 0 < ℓ v) (w : ℝ → ℝ) (hw : ∀ t, (⨅ v, ℓ v) ≤ t → 0 < w t)
    (hℓ_inf : 0 < ⨅ v, ℓ v) (hℓ_sup : BddAbove (Set.range ℓ))
    (hw_int : IntegrableOn (fun t ↦ (w t)⁻¹) (Set.Ici (⨅ v, ℓ v)))
    (hw_mono : MonotoneOn w (Set.Ici (⨅ v, ℓ v)))
    (ρ : V) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hχ_indep : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hχ_law : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, (Set.range fun n ↦
      (skeleton (neighborSet_nonempty_of_connected hconn) w ℓ ρ (fun e k ↦ χ e k ω) n).pos).Finite := by exact NonlinearVRJP.Provider.finite_range_ae hconn hdeg ℓ hℓ w hw hℓ_inf hℓ_sup hw_int hw_mono ρ P χ hχ_indep hχ_law

end NonlinearVRJP
