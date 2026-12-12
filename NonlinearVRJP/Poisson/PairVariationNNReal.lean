/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.PairVariation
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Variation and jump estimates on the nonnegative half-line

For conditions (iv) and (v) of Proposition 4.1 (`paper/main.tex`, lines
642–651), we estimate the variation of the drift and the adapted bounds
for the conditional second moments at both distances (lines 1208–1283
and 1530–1591). We take the variation over partitions in nonnegative time.
-/

public section

open SimpleGraph Finset Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped NNReal

namespace NonlinearVRJP

private lemma variation_Ioi_nonneg (f : ℝ → ℝ) (t : ℝ≥0) :
    eVariationOn (fun u : ℝ≥0 ↦ f u) (Ioi t) = eVariationOn f (Ioi (t : ℝ)) := by
  have he : (fun u : ℝ≥0 ↦ (u : ℝ)) '' Ioi t = Ioi (t : ℝ) := by
    ext u
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact hs
    · intro hu
      exact ⟨⟨u, t.2.trans (le_of_lt hu)⟩, hu, rfl⟩
  exact (eVariationOn.comp_eq_of_monotoneOn f (t := Ioi t)
    (fun u : ℝ≥0 ↦ (u : ℝ)) (fun _ _ _ _ h ↦ h)).trans (congrArg (eVariationOn f) he)

variable {V Ω : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [G.LocallyFinite] [DecidableRel G.Adj] {c β C r : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}

local notation "A" => (∑ v, ℓ v)

/-- On both pair events the tail variation is negligible compared with α
and the adapted jump bound is negligible compared with α squared. -/
theorem ae_pair_variation_and_jumps_nnreal [Nontrivial V]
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
      let D := fun i j (t : ℝ≥0) ↦ phiDrift g c w ℓ ρ Y i j t
      let α := fun (p : ℕ) (t : ℝ≥0) ↦ Real.sqrt (reciprocalTail w p ((t : ℝ) + A))
      let bounds := fun (i j : V) (p : ℕ) (σ : ℝ≥0 → ℝ) ↦
        (∀ᶠ t in atTop, BoundedVariationOn (D i j) (Ioi t)) ∧
        (fun t ↦ (eVariationOn (D i j) (Ioi t)).toReal) =o[atTop] (α p) ∧
        σ =o[atTop] (fun t ↦ α p t ^ 2)
      (∀ i j : V, G.Adj i j →
        0 < liminf (fun t ↦ min (R i t) (R j t) / (∑ v, R v t)) atTop →
        bounds i j 3 (fun t ↦ (1 / (R i t * R j t)) ^ 2)) ∧
      (∀ i j : V, G.dist i j = 2 →
        0 < liminf (fun t ↦ min (T i t) (T j t) / t) atTop →
        bounds i j 2 (fun t ↦ (2 / (w c * min (R i t) (R j t))) ^ 2)) := by
  have ha : c ≤ A := (hc ρ).trans (single_le_sum (f := ℓ) (fun v _ ↦ (hpos v).le) (mem_univ ρ))
  have ht : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [ae_pair_variation_and_jumps hconn hw hm hc hpos hC hint hβ hconst hr
    hscale hlower ρ P χ hind hlaw] with ω hω
  intro g Y T R D α bounds
  let d := phiDrift g c w ℓ ρ Y
  have h (i j : V) (p : ℕ) (hp : 1 ≤ p) {J : ℝ → ℝ}
      (hb : (∀ᶠ t in atTop, BoundedVariationOn (d i j) (Ioi t)) ∧
        (fun t ↦ (eVariationOn (d i j) (Ioi t)).toReal) =o[atTop]
          (fun t ↦ Real.sqrt (reciprocalTail w p (t + A))) ∧
        J =o[atTop] (fun t ↦ reciprocalTail w p (t + A))) :
      bounds i j p (fun t ↦ J t) := by
    refine ⟨?_, (hb.2.1.comp_tendsto ht).congr_left ?_,
      (hb.2.2.comp_tendsto ht).congr_right ?_⟩
    · filter_upwards [ht.eventually hb.1] with t hbt
      exact fun he ↦ hbt ((variation_Ioi_nonneg (d i j) t).symm.trans he)
    · exact fun t ↦ congrArg ENNReal.toReal (variation_Ioi_nonneg (d i j) t).symm
    · exact fun t ↦ (Real.sq_sqrt (reciprocalTail_pos hw hm hC.continuousOn hint hp
        (ha.trans (le_add_of_nonneg_left t.2))).le).symm
  exact ⟨fun i j hij hl ↦ h i j 3 (by decide) (hω.1 i j hij hl).2,
    fun i j hij hl ↦ h i j 2 (by decide) (hω.2 i j hij hl).2⟩

end NonlinearVRJP
