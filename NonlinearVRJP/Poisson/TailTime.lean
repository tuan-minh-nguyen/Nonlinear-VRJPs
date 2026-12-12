/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.SeparatedTail
public import NonlinearVRJP.Poisson.TimeChange

/-!
# Time intervals for the estimates on both pair events

For Propositions 5.5 and 5.7 (`paper/main.tex`, lines 1148–1177 and
1493–1510) we establish the bounds of Proposition 4.1(ii)–(iii) for
the integrals of Λ. The identification with the predictable quadratic
variation in Proposition 5.1(a) is a separate assertion.
-/

public section

open SimpleGraph Finset Filter Topology MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal

namespace NonlinearVRJP

variable {V Ω : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [G.LocallyFinite] [DecidableRel G.Adj] {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}

local notation "A" => (∑ v, ℓ v)

/-- We choose the time change before sampling the clocks. It is common
to all pairs and both powers. We estimate the integrals over (t, τ(t)]
and (t, ∞) on the respective events in Propositions 5.5 and 5.7. -/
theorem exists_timeChange_ae_pair_estimates [Nontrivial V]
    (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c))
    (hc : ∀ v, c ≤ ℓ v) (hpos : ∀ v, 0 < ℓ v)
    (hC : ContDiffOn ℝ 1 w (Ici c)) (hint : IntegrableOn (fun u ↦ (w u)⁻¹) (Ici c))
    (hlower : ∀ q > 0, ∃ ε > 0, ∀ᶠ t in atTop, ε ≤ w (q * t) / w t)
    (ρ : V) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (χ : G.Dart → ℕ → Ω → ℝ)
    (hind : iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∃ τ : ℝ → ℝ, ContinuousOn τ (Ici 0) ∧ MonotoneOn τ (Ici 0) ∧
      (∀ t, 0 ≤ t → t < τ t) ∧
      (∀ t, 0 ≤ t → Tendsto (fun n : ℕ ↦ τ^[n] t) atTop atTop) ∧
      ∀ᵐ ω ∂P,
        let g := neighborSet_nonempty_of_connected hconn
        let Y := fun e k ↦ χ e k ω
        let T := localTime g w ℓ ρ Y
        let I := {i | totalLocalTime g w ℓ ρ Y i = ⊤}
        let F := bracketIntegrand g w ℓ ρ Y
        let bounds := fun (i j : V) (p : ℕ) ↦
          let α := fun t ↦ Real.sqrt (reciprocalTail w p (t + A))
          ((fun t ↦ α t ^ 2 - α (τ t) ^ 2) =O[atTop] (fun t ↦ ∫ u in Ioc t (τ t), F i j u)) ∧
          ((fun t ↦ ∫ u in Ioi t, F i j u) =O[atTop] (fun t ↦ α t ^ 2))
        (∀ i j : V, G.Adj i j →
          0 < liminf (fun t ↦ min (w (T i t)) (w (T j t)) / (∑ v, w (T v t))) atTop →
          bounds i j 3) ∧
        ((∀ v ∈ I, ∀ z ∈ I, v ≠ z → 2 ≤ G.dist v z) →
          ∀ i j : V, G.dist i j = 2 →
          0 < liminf (fun t ↦ min (T i t) (T j t) / t) atTop → bounds i j 2) := by
  have ha : c ≤ A := (hc ρ).trans
    (single_le_sum (f := ℓ) (fun v _ ↦ (hpos v).le) (mem_univ ρ))
  obtain ⟨τ, hct, hmt, hlt, htend, hR⟩ :=
    exists_timeChange_reciprocalTail hw hm hC.continuousOn hint ha
  refine ⟨τ, hct, hmt, hlt, htend, ?_⟩
  have hp (p : ℕ) (h : 1 ≤ p) (t : ℝ) (ht : 0 ≤ t) :
      0 < reciprocalTail w p (t + A) :=
    reciprocalTail_pos hw hm hC.continuousOn hint h (ha.trans (le_add_of_nonneg_left ht))
  filter_upwards [ae_pair_bracket_tails hconn hw hm hc hpos hC hint hlower ρ P χ hind hlaw]
    with ω hω
  intro g Y T I F bounds
  constructor
  · intro i j hij hlim
    exact integral_estimates_of_timeChange (hp 3 (by decide)) hlt (hR 3 (Or.inr rfl))
      (hω.1 i j hij hlim)
  · intro hsep i j hij hlim
    exact integral_estimates_of_timeChange (hp 2 (by decide)) hlt (hR 2 (Or.inl rfl))
      (hω.2 hsep i j hij hlim)

end NonlinearVRJP
