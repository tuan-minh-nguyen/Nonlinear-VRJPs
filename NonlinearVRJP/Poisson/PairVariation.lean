/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.DriftTail
public import NonlinearVRJP.Poisson.PairLimit
public import NonlinearVRJP.Poisson.JumpBounds
import NonlinearVRJP.Poisson.DriftBounds
import NonlinearVRJP.Poisson.WeightGrowth
import NonlinearVRJP.Poisson.SeparatedWeights
import NonlinearVRJP.Localisation.ClusterComparison
import NonlinearVRJP.Construction.ClockStrongLaw
import NonlinearVRJP.Localisation.NonExplosion
import Mathlib.Tactic.Ring

/-!
# The variation and jump estimates for both pairs

In `paper/main.tex`, lines 1208–1283 and 1530–1591, we estimate the
variation of the drift and the squares of the jumps in Propositions 5.5
and 5.7. At distance two the variation and jump estimates hold without
separation. The upper estimate for the integral of Λ still uses separation.
-/

public section

open SimpleGraph Finset Filter MeasureTheory ProbabilityTheory Set Asymptotics

namespace NonlinearVRJP

open Poisson

variable {V Ω : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [G.LocallyFinite] [DecidableRel G.Adj] {c β C r : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}

local notation "A" => (∑ v, ℓ v)

/-- On a single event of probability one, we prove the little-o estimate
for total variation and bound all future jumps by a quantity determined by
the current local times. Its square is negligible compared with the tail
integral for the pair. -/
theorem ae_pair_variation_and_jumps [Nontrivial V]
    (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c))
    (hc : ∀ v, c ≤ ℓ v) (hpos : ∀ v, 0 < ℓ v)
    (hC : ContDiffOn ℝ 1 w (Ici c)) (hint : IntegrableOn (fun u ↦ (w u)⁻¹) (Ici c))
    (hβ : 1 < β) (hconst : 0 < C) (hr : 0 < r)
    (hscale : ∀ t, c ≤ t → ∀ q : ℝ, 0 < q → q ≤ r → c ≤ q * t → w (q * t) ≤ C * q ^ β * w t)
    (hlower : ∀ q > 0, ∃ ε > 0, ∀ᶠ t in atTop, ε ≤ w (q * t) / w t)
    (ρ : V) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hind : iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∀ᵐ ω ∂P,
      let g := neighborSet_nonempty_of_connected hconn
      let Y := fun e k ↦ χ e k ω
      let T := localTime g w ℓ ρ Y
      let R := fun i t ↦ w (T i t)
      let M := compensatedPhi g c w ℓ ρ Y
      let D := phiDrift g c w ℓ ρ Y
      let bounds := fun (i j : V) (p : ℕ) (J : ℝ → ℝ) ↦
        (∀ t s, 0 ≤ t → t ≤ s → |jumpAt (M i j) s| ≤ J t) ∧
        (∀ᶠ t in atTop, BoundedVariationOn (D i j) (Ioi t)) ∧
        (fun t ↦ (eVariationOn (D i j) (Ioi t)).toReal) =o[atTop]
          (fun t ↦ Real.sqrt (reciprocalTail w p (t + A))) ∧
        (fun t ↦ J t ^ 2) =o[atTop] (fun t ↦ reciprocalTail w p (t + A))
      (∀ i j : V, G.Adj i j →
        0 < liminf (fun t ↦ min (R i t) (R j t) / (∑ v, R v t)) atTop →
        bounds i j 3 (fun t ↦ 1 / (R i t * R j t))) ∧
      (∀ i j : V, G.dist i j = 2 →
        0 < liminf (fun t ↦ min (T i t) (T j t) / t) atTop →
        bounds i j 2 (fun t ↦ 2 / (w c * min (R i t) (R j t)))) := by
  have hdeg := (Set.finite_range fun i ↦ G.degree i).bddAbove
  have hℓ := (Set.finite_range ℓ).bddAbove
  obtain ⟨b, hb, hscale'⟩ :=
    hlower (1 / Fintype.card V) (one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  filter_upwards [ae_clock_regular hconn P χ hind hlaw,
    ae_tendsto_skeleton_time_of_bounded_degree hconn hdeg hw hm hc hℓ ρ P χ hind hlaw,
    ae_cluster_comparison_and_linear_growth hw hm hC.continuousOn hc hpos hβ hconst hr hscale
      hconn hdeg hℓ hint ρ P χ hind hlaw] with ω hω ht hlin
  intro g Y T R M D bounds
  obtain ⟨a, ha, hla⟩ := hlin.2
  obtain ⟨B, hB, hg⟩ :=
    exists_weight_growth_bound hw hm hc hpos hω.1 hlower ht ha hla
  have hW := eventually_sum_weight_ge hw hm hc hω.1 ht hscale'
  have hz (u : ℝ) (hu : 0 ≤ u) (v : V) : c ≤ T v u :=
    (hc v).trans (localTime_mem_Icc hw hc hω.1 v hu).1
  have hR (u : ℝ) (hu : 0 ≤ u) (v : V) : 0 < R v u := hw _ (hz u hu v)
  have hf (i j : V) := fun s (hs : 0 ≤ s) ↦
    intervalIntegrable_phiPartial hconn hw hc hω.1 hC ht i j hs
  constructor
  · intro i j hij hlim
    obtain ⟨ε, hε, hpair⟩ := exists_fraction_of_liminf_pos
      (f := R i) (g := R j) («W» := fun t ↦ ∑ v, R v t)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t h ↦ ⟨(hR t h i).le, (hR t h j).le,
        sum_pos (fun v _ ↦ hR t h v) Finset.univ_nonempty⟩) hlim
    refine ⟨fun _ _ ht₀ hs ↦ abs_jumpAt_le_of_adj hconn hw hm hc hω.1 hC ht hij ht₀ hs,
      variation_and_jump_estimates hw hm hc hω.1 hC ht hint hlower hB hg
        (J := fun t ↦ 1 / (R i t * R j t)) (n := 2) (p := 3)
        (K := 1 / (ε * b) ^ 2) (by positivity) (by decide) (by decide) (by decide)
        ?_ (hf i j) ?_⟩
    · filter_upwards [hpair, hW, eventually_ge_atTop (c - A)] with u hu hwu hcu
      have hw' := hw _ (sub_le_iff_le_add.mp hcu)
      have hle := mul_le_mul_of_nonneg_left hwu hε.le
      have hl := hle.trans hu.1
      have hr' := hle.trans hu.2
      have hpos' := mul_pos hε (mul_pos hb hw')
      rw [abs_of_pos (one_div_pos.mpr (mul_pos (hpos'.trans_le hl) (hpos'.trans_le hr'))),
        div_div, ← mul_pow, mul_assoc, sq]
      exact one_div_le_one_div_of_le (mul_pos hpos' hpos')
        (mul_le_mul hl hr' hpos'.le (hpos'.trans_le hl).le)
    · intro u hu
      refine (abs_phiPartial_le_of_adj hconn hw hm hC hij _ (hz u hu)).trans_eq ?_
      simp only [R, div_eq_mul_inv, mul_inv_rev]
      ring
  · intro i j hij hlim
    obtain ⟨ε, hε, hpair⟩ := exists_pair_weight_fraction (hG := g) (ρ := ρ) hw hm hc hpos
      hω.1 hlower i j hlim
    have hwc := hw c le_rfl
    refine ⟨fun _ _ ht₀ hs ↦ abs_jumpAt_le_of_dist_eq_two hconn hw hm hc hω.1 hC ht hij ht₀ hs,
      variation_and_jump_estimates hw hm hc hω.1 hC ht hint hlower hB hg
        (J := fun t ↦ 2 / (w c * min (R i t) (R j t))) (n := 1) (p := 2)
        (K := 2 / (w c * (ε * b))) (by positivity) (by decide) (by decide) (by decide)
        ?_ (hf i j) ?_⟩
    · filter_upwards [hpair, hW, eventually_ge_atTop (c - A)] with u hu hwu hcu
      have hw' := hw _ (sub_le_iff_le_add.mp hcu)
      have hl := (mul_le_mul_of_nonneg_left hwu hε.le).trans hu
      have hpos' := mul_pos hε (mul_pos hb hw')
      rw [abs_of_pos (div_pos two_pos (mul_pos hwc (hpos'.trans_le hl))),
        pow_one, div_div, mul_assoc, mul_assoc]
      exact div_le_div_of_nonneg_left two_pos.le (mul_pos hwc hpos')
        (mul_le_mul_of_nonneg_left hl hwc.le)
    · intro u hu
      refine (abs_phiPartial_le_of_dist_eq_two hconn hw hm hC hij hwc
        (fun v ↦ hm le_rfl (hz u hu v) (hz u hu v)) _ (hz u hu)).trans_eq ?_
      simp only [R, div_eq_mul_inv, mul_inv_rev]
      ring

end NonlinearVRJP
