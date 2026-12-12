/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.Defs
import NonlinearVRJP.Provider.Localisation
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
# Theorem 1.2(b), version 2

The author approved this successor on 12 December 2026. We take the exponent
in `paper/main.tex`, lines 140–148, to be real. We keep all other hypotheses
and conclusions of version 1. We prove localisation by excluding the two pair
events on finite balls. See `frozen/manifest.json` for the approved statement.
-/

public section

noncomputable section

open SimpleGraph MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- **Theorem 1.2(b)** (paper, lines 140–148). -/
theorem exists_unique_vertex_totalLocalTime_eq_top_ae [Infinite V] (hconn : G.Connected)
    (hdeg : BddAbove (Set.range fun v ↦ G.degree v))
    (ℓ : V → ℝ) (hℓ : ∀ v, 0 < ℓ v) (w : ℝ → ℝ) (hw : ∀ t, (⨅ v, ℓ v) ≤ t → 0 < w t)
    (hℓ_inf : 0 < ⨅ v, ℓ v) (hℓ_sup : BddAbove (Set.range ℓ))
    (hw_int : IntegrableOn (fun t ↦ (w t)⁻¹) (Set.Ici (⨅ v, ℓ v)))
    (hw_mono : MonotoneOn w (Set.Ici (⨅ v, ℓ v)))
    (hw_C1 : ContDiffOn ℝ 1 w (Set.Ici (⨅ v, ℓ v)))
    (hw_scale : ∃ β : ℝ, 1 < β ∧ ∃ C > 0, ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ t, (⨅ v, ℓ v) ≤ t →
      ∀ c, 0 < c → c ≤ c₀ → (⨅ v, ℓ v) ≤ c * t → w (c * t) ≤ C * c ^ β * w t)
    (hw_lower : ∀ c > 0, ∃ ε > 0, ∀ᶠ t in atTop, ε ≤ w (c * t) / w t)
    (ρ : V) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hχ_indep : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hχ_law : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, ∃ v,
      (totalLocalTime (neighborSet_nonempty_of_connected hconn) w ℓ ρ (fun e k ↦ χ e k ω) v = ⊤ ∧
        ∀ u, totalLocalTime (neighborSet_nonempty_of_connected hconn) w ℓ ρ
          (fun e k ↦ χ e k ω) u = ⊤ → u = v) ∧
      (∀ u, G.Adj v u → {n | (skeleton (neighborSet_nonempty_of_connected hconn) w ℓ ρ
          (fun e k ↦ χ e k ω) n).pos = u}.Infinite) ∧
      (∀ u, 2 ≤ G.dist v u → {n | (skeleton (neighborSet_nonempty_of_connected hconn) w ℓ ρ
          (fun e k ↦ χ e k ω) n).pos = u}.Finite) := by exact NonlinearVRJP.Provider.exists_unique_vertex_totalLocalTime_eq_top_ae hconn hdeg ℓ hℓ w hw hℓ_inf hℓ_sup hw_int hw_mono hw_C1 hw_scale hw_lower ρ P χ hχ_indep hχ_law

end NonlinearVRJP
