/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.ZeroDrift
public import NonlinearVRJP.Poisson.PairBracket
public import NonlinearVRJP.Poisson.PairVariationNNReal
public import NonlinearVRJP.Poisson.DriftAdapted
public import NonlinearVRJP.Poisson.PairMeasurable
public import NonlinearVRJP.Poisson.SeparationEvent

/-!
# The two applications of the non-convergence theorem

For Propositions 5.5 and 5.7 (`paper/main.tex`, lines 1068–1290 and
1374–1598), we centre the sum of the martingale and the continuous
finite variation process at its deterministic limit on each pair event.
We verify the conditions of Proposition 4.1 for Ψ = 0 and the same
completed right-continuous filtration throughout. We also verify the
stronger bounds on compact time intervals and on all future jumps
in the special case used here.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace NonlinearVRJP

open scoped NNReal MeasureTheory.Filtration
open Topology Poisson

private lemma jumpAt_toNNReal (f : ℝ → ℝ) (t : ℝ) :
    jumpAt (fun s ↦ f s.toNNReal) t = jumpAt f t := by
  simp only [jumpAt, Real.coe_toNNReal _ (le_max_right _ _)]

open SimpleGraph

variable {Ω V : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
  [Nontrivial V] [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [G.LocallyFinite] [DecidableRel G.Adj]
  {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t)
  (hm : MonotoneOn w (Ici c)) (hc : ∀ v, c ≤ ℓ v) (hC : ContDiffOn ℝ 1 w (Ici c))
  (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "Y" => (fun ω e k ↦ χ e k ω)
local notation "X" => (fun ω ↦ position g w ℓ ρ (Y ω))
local notation "L" => (fun ω ↦ localTime g w ℓ ρ (Y ω))
local notation "ℱ" => (positionFiltration P X
  (measurable_position_history_finite hconn hw hm hc ρ χ hind hlaw))₊

include hw hm hc hC hind hlaw

omit hm hind hC [IsProbabilityMeasure P] [MeasurableSpace V] [MeasurableSingletonClass V] [P.IsComplete] in
theorem ae_compensatedPhi_zero (i j : V) :
    ∀ᵐ ω ∂P, compensatedPhi g c w ℓ ρ (Y ω) i j 0 = 0 := by
  have : Countable G.Dart := Dart.toProd_injective.countable
  have hp : ∀ᵐ ω ∂P, ∀ e n, 0 < χ e n ω :=
    ae_all_iff.mpr fun e ↦ ae_all_iff.mpr fun n ↦ ae_pos_of_hasLaw_expMeasure (hlaw e n)
  filter_upwards [hp] with ω hω
  have hL (v : V) : L ω v 0 = ℓ v :=
    localTime_skeleton_time hw hc (fun e n ↦ (hω e n).le) 0 v
  have hx : X ω 0 = ρ := position_zero_of_pos hw hc hω
  simp only [compensatedPhi, hx, hL, sub_self, intervalIntegral.integral_same]

variable {β C r : ℝ} (hpos : ∀ v, 0 < ℓ v)
  (hint : IntegrableOn (fun u ↦ (w u)⁻¹) (Ici c))
  (hβ : 1 < β) (hconst : 0 < C) (hr : 0 < r)
  (hscale : ∀ t, c ≤ t → ∀ q : ℝ, 0 < q → q ≤ r → c ≤ q * t → w (q * t) ≤ C * q ^ β * w t)
  (hlower : ∀ q > 0, ∃ ε > 0, ∀ᶠ t in atTop, ε ≤ w (q * t) / w t)

include hpos hint hβ hconst hr hscale hlower

/-- The two applications of Proposition 4.1. We verify the hypotheses
for the same deterministic time change and prove convergence to zero
on the corresponding events. The probability of these events is the
remaining assertion of Propositions 5.5 and 5.7. -/
theorem exists_timeChange_pair_conditions :
    let α := fun (p : ℕ) (t : ℝ≥0) ↦ Real.sqrt (reciprocalTail w p ((t : ℝ) + ∑ v, ℓ v))
    let W := fun v (t : ℝ) ω ↦ w (L ω v t)
    let S := {ω |
      let I := {v | totalLocalTime g w ℓ ρ (Y ω) v = ⊤}
      ∀ v ∈ I, ∀ z ∈ I, v ≠ z → 2 ≤ G.dist v z}
    ∃ τ : ℝ≥0 → ℝ≥0, ∀ i j : V,
      let M := fun (t : ℝ≥0) ω ↦ compensatedPhi g c w ℓ ρ (Y ω) i j t
      let D := fun (t : ℝ≥0) ω ↦ phiDrift g c w ℓ ρ (Y ω) i j t
      let z := (∫ u in Ioi (ℓ j), (w u)⁻¹) - (∫ u in Ioi (ℓ i), (w u)⁻¹) -
        phiAt G (fun v ↦ w (ℓ v)) i j ρ
      ∃ B : ℝ≥0 → Ω → ℝ,
        let onEvent := fun Γ p σ ↦ ZeroDriftConditions P ℱ Γ M D B σ (α p) τ ∧
          ∀ᵐ ω ∂P, ω ∈ Γ → Tendsto (fun t ↦ M t ω + D t ω - z) atTop (𝓝 0)
        (G.Adj i j → onEvent
          {ω | 0 < liminf (fun t ↦ min (W i t ω) (W j t ω) / (∑ v, W v t ω)) atTop}
          3 (fun t ω ↦ (1 / (W i t ω * W j t ω)) ^ 2)) ∧
        (G.dist i j = 2 → onEvent
          (S ∩ {ω | 0 < liminf (fun t ↦ min (L ω i t) (L ω j t) / t) atTop})
          2 (fun t ω ↦ (2 / (w c * min (W i t ω) (W j t ω))) ^ 2)) := by
  intro α W S
  obtain ⟨τ, hct, hmt, hlt, ht, hα, hB⟩ :=
    exists_timeChange_ae_pair_bracket hconn hw hm hc hC ρ χ hind hlaw hpos hint hlower
  refine ⟨τ, ?_⟩
  intro i j M D z
  obtain ⟨B, hpB, hiB, hMB, hcompact, hb⟩ := hB i j
  refine ⟨B, ?_⟩
  intro onEvent
  obtain ⟨h2, hcad, hM, -⟩ :=
    martingale_compensatedPhi_bracket hconn hw hm hc hC ρ χ hind hlaw i j
  have h0 := ae_compensatedPhi_zero hconn hw hc ρ χ hlaw i j
  have hD := stronglyAdapted_phiDrift hconn hw hm hc hC ρ χ hind hlaw i j
  have hpath := ae_phiDrift_paths hconn hw hm hc hC ρ χ hind hlaw i j
  have hΓ := measurableSet_pair_ratios hconn hw hm hc hC ρ χ hind hlaw i j
  have hσ := adapted_jump_bounds hconn hw hm hc hC ρ χ hind hlaw i j
  have hv := ae_pair_variation_and_jumps_nnreal hconn hw hm hc hpos hC hint hβ hconst hr
    hscale hlower ρ P χ hind hlaw
  have hlim := ae_pair_limit_of_liminf_pos hconn hw hm hc hC hpos hint ρ P χ hind hlaw
  have hclocks := ae_clock_regular hconn P χ hind hlaw
  have htend := ae_tendsto_skeleton_time_of_finite hconn hw hm hc ρ P χ hind hlaw
  have htime : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  constructor
  · intro hij
    refine ⟨⟨inferInstance, inferInstance, hΓ.1, hM, h2, h0.and hcad, hD, hpath,
      hpB, hiB, hMB, hα 3 (by decide), ⟨hct, hmt, hlt, ht⟩, ?_, ?_,
      ⟨hσ.1, fun t ω ↦ (hσ.2.2.1 t ω).1, hσ.2.2.2.mono fun _ h ↦ h.1⟩,
      ?_, hcompact, ?_⟩, ?_⟩
    · exact hb.mono fun _ h ↦ h.1 hij
    · exact hv.mono fun _ h ↦ h.1 i j hij
    · intro t T hT hle
      have h := (condExp_sq_jumpAt_stoppingTime_right hconn hw hm hc hC ρ χ hind hlaw
        i j t hT hle).1 hij
      dsimp only [M]
      simp only [jumpAt_toNNReal]
      exact h
    · filter_upwards [hclocks, htend] with ω hω hd
      intro s t hst
      dsimp only [M]
      rw [jumpAt_toNNReal]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_jumpAt_le_of_adj hconn hw hm hc hω.1 hC hd hij s.2 hst) 2
    · filter_upwards [hlim] with ω hω
      intro he
      have h := ((hω i j (Or.inl ⟨hij, he⟩)).comp htime).sub_const z
      rw [show _ - z = 0 from sub_self z] at h
      exact h
  · intro hij
    have hs := measurableSet_separated hconn hw hm hc ρ χ hind hlaw
    refine ⟨⟨inferInstance, inferInstance, hs.inter hΓ.2, hM, h2, h0.and hcad, hD, hpath,
      hpB, hiB, hMB, hα 2 (by decide), ⟨hct, hmt, hlt, ht⟩, ?_, ?_,
      ⟨hσ.2.1, fun t ω ↦ (hσ.2.2.1 t ω).2, hσ.2.2.2.mono fun _ h ↦ h.2⟩,
      ?_, hcompact, ?_⟩, ?_⟩
    · exact hb.mono fun _ h he ↦ h.2 he.1 hij he.2
    · exact hv.mono fun _ h he ↦ h.2 i j hij he.2
    · intro t T hT hle
      have h := (condExp_sq_jumpAt_stoppingTime_right hconn hw hm hc hC ρ χ hind hlaw
        i j t hT hle).2 hij
      dsimp only [M]
      simp only [jumpAt_toNNReal]
      exact h
    · filter_upwards [hclocks, htend] with ω hω hd
      intro s t hst
      dsimp only [M]
      rw [jumpAt_toNNReal]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_jumpAt_le_of_dist_eq_two hconn hw hm hc hω.1 hC hd hij s.2 hst) 2
    · filter_upwards [hlim] with ω hω
      intro he
      have h := ((hω i j (Or.inr ⟨hij, he.2⟩)).comp htime).sub_const z
      rw [show _ - z = 0 from sub_self z] at h
      exact h

end NonlinearVRJP
