/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.PairConditions
public import NonlinearVRJP.Nonconvergence.Exclusion
public import NonlinearVRJP.Localisation.BallTransfer
public import NonlinearVRJP.Construction.ClockCompletion

/-!
# Localisation by exclusion of the two pair events

In Propositions 5.5 and 5.7 (`paper/main.tex`, lines 1068–1070 and
1374–1383) we apply the zero-drift non-convergence estimate to pairs
at distances one and two. We work on the completion of the original
probability space and transfer the almost sure conclusions back.
For Theorem 5.8 and Theorem 1.2(b) (lines 1605–1607 and 2112–2183),
we combine the two exclusions with the restriction to finite balls.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace NonlinearVRJP

open SimpleGraph Topology
open scoped NNReal

variable {V Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Nontrivial V] {G : SimpleGraph V} [G.LocallyFinite] {c β C r : ℝ}
  {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c))
  (hc : ∀ v, c ≤ ℓ v) (hpos : ∀ v, 0 < ℓ v)
  (hC : ContDiffOn ℝ 1 w (Ici c)) (hint : IntegrableOn (fun u ↦ (w u)⁻¹) (Ici c))
  (hβ : 1 < β) (hconst : 0 < C) (hr : 0 < r)
  (hscale : ∀ t, c ≤ t → ∀ q : ℝ, 0 < q → q ≤ r → c ≤ q * t → w (q * t) ≤ C * q ^ β * w t)
  (hlower : ∀ q > 0, ∃ ε > 0, ∀ᶠ t in atTop, ε ≤ w (q * t) / w t)
  (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "Y" => (fun ω e k ↦ χ e k ω)

include hw hm hc hpos hC hint hβ hconst hr hscale hlower hind hlaw

private theorem ae_no_pair_complete [Fintype V] [P.IsComplete] :
    ∀ᵐ ω ∂P, ¬ pairEvent g w ℓ ρ (Y ω) := by
  classical
  let : MeasurableSpace V := ⊤
  let : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  obtain ⟨τ, hτ⟩ := exists_timeChange_pair_conditions hconn hw hm hc hC ρ χ hind hlaw
    hpos hint hβ hconst hr hscale hlower
  let I := fun ω ↦ {v | totalLocalTime g w ℓ ρ (Y ω) v = ⊤}
  let T := fun ω ↦ localTime g w ℓ ρ (Y ω)
  have ha (i j : V) : ∀ᵐ ω ∂P, G.Adj i j →
      ¬ 0 < liminf (fun t ↦ min (w (T ω i t)) (w (T ω j t)) / (∑ v, w (T ω v t))) atTop := by
    obtain ⟨B, h, -⟩ := hτ i j
    by_cases hij : G.Adj i j
    · exact ((h hij).1.ae_not_mem (h hij).2).mono fun _ hω _ ↦ hω
    · exact Eventually.of_forall fun _ h ↦ (hij h).elim
  have hd (i j : V) : ∀ᵐ ω ∂P, G.dist i j = 2 →
      (∀ u ∈ I ω, ∀ v ∈ I ω, u ≠ v → 2 ≤ G.dist u v) →
      ¬ 0 < liminf (fun t ↦ min (T ω i t) (T ω j t) / t) atTop := by
    obtain ⟨B, -, h⟩ := hτ i j
    by_cases hij : G.dist i j = 2
    · exact ((h hij).1.ae_not_mem (h hij).2).mono fun _ hω _ hs hr ↦ hω ⟨hs, hr⟩
    · exact Eventually.of_forall fun _ h ↦ (hij h).elim
  filter_upwards [ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (ha i)),
    ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (hd i))] with ω ha' hd'
  rintro (⟨i, j, hij, h⟩ | ⟨hs, i, j, hij, h⟩)
  · exact ha' i j hij h
  · exact hd' i j hij hs h

/-- We exclude both events simultaneously for all pairs. -/
theorem ae_no_pair [Fintype V] :
    ∀ᵐ ω ∂P, ¬ pairEvent g w ℓ ρ (Y ω) := by
  let χ' : G.Dart → ℕ → NullMeasurableSpace Ω P → ℝ := χ
  obtain ⟨hind', hlaw'⟩ := clock_law_completion hind (fun q ↦ hlaw q.1 q.2)
  exact ae_no_pair_complete hconn hw hm hc hpos hC hint hβ hconst hr hscale hlower ρ
    χ' hind' (fun e k ↦ hlaw' (e, k))

/-- Proposition 5.5. For neighbours the smaller relative weight has
limit inferior zero. -/
theorem ae_liminf_min_weight_div_sum_eq_zero [Fintype V] {i j : V} (hij : G.Adj i j) :
    ∀ᵐ ω ∂P, let T := localTime g w ℓ ρ (Y ω)
      liminf (fun t ↦ min (w (T i t)) (w (T j t)) / (∑ k, w (T k t))) atTop = 0 := by
  filter_upwards [ae_no_pair hconn hw hm hc hpos hC hint hβ hconst hr hscale hlower ρ
    χ hind hlaw, ae_clock_regular hconn P χ hind hlaw] with ω hn hω
  intro T
  refine le_antisymm (not_lt.mp fun h ↦ hn (.inl ⟨i, j, hij, h⟩)) ?_
  have hb : ∀ᶠ t in atTop, min (w (T i t)) (w (T j t)) / (∑ k, w (T k t)) ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hp (k : V) : 0 < w (T k t) :=
      hw _ ((hc k).trans (localTime_mem_Icc hw hc hω.1 k ht).1)
    have hW : 0 < ∑ k, w (T k t) := Finset.sum_pos (fun k _ ↦ hp k) Finset.univ_nonempty
    exact ⟨div_nonneg (le_min (hp i).le (hp j).le) hW.le, (div_le_one hW).mpr
      ((min_le_left _ _).trans (Finset.single_le_sum (fun k _ ↦ (hp k).le) (Finset.mem_univ i)))⟩
  exact le_liminf_of_le (isBoundedUnder_of_eventually_le
    (hb.mono fun _ h ↦ h.2)).isCoboundedUnder_ge (hb.mono fun _ h ↦ h.1)

/-- Proposition 5.7. We retain the intersection with the separation
event for all vertices of infinite local time. -/
theorem measure_separated_pair_eq_zero [Fintype V] {i j : V} (hij : G.dist i j = 2) :
    P {ω | let T := localTime g w ℓ ρ (Y ω)
           let I := {v | totalLocalTime g w ℓ ρ (Y ω) v = ⊤}
           0 < liminf (fun t ↦ min (T i t) (T j t) / t) atTop ∧
             ∀ u ∈ I, ∀ v ∈ I, u ≠ v → 2 ≤ G.dist u v} = 0 := by
  refine measure_mono_null ?_ (ae_iff.mp
    (ae_no_pair hconn hw hm hc hpos hC hint hβ hconst hr hscale hlower ρ χ hind hlaw))
  exact fun _ he hn ↦ hn (.inr ⟨he.2, i, j, hij, he.1⟩)

/-- Theorem 5.8. Almost surely exactly one vertex has infinite local time. -/
theorem ae_unique_on_finite_graph [Fintype V] :
    ∀ᵐ ω ∂P, ∃! i, totalLocalTime g w ℓ ρ (Y ω) i = ⊤ := by
  filter_upwards [ae_no_pair hconn hw hm hc hpos hC hint hβ hconst hr hscale hlower ρ χ
    hind hlaw, ae_unique_or_pair hconn hw hm hC.continuousOn hc hpos hint hβ hconst
    hr hscale hlower ρ P χ hind hlaw] with ω hn ha
  exact ha.resolve_right hn

/-- Theorem 1.2(b). We apply the finite-graph result on every ball. -/
theorem ae_star_of_reinforcement (hdeg : BddAbove (Set.range fun v ↦ G.degree v))
    (hℓ : BddAbove (Set.range ℓ)) :
    ∀ᵐ ω ∂P,
      let X := fun n ↦ (skeleton g w ℓ ρ (Y ω) n).pos
      let L := totalLocalTime g w ℓ ρ (Y ω)
      ∃ v, (L v = ⊤ ∧ ∀ u, L u = ⊤ → u = v) ∧
        (∀ u, G.Adj v u → {n | X n = u}.Infinite) ∧
        (∀ u, 2 ≤ G.dist v u → {n | X n = u}.Finite) := by
  have hball (n : ℕ) : ∀ᵐ ω ∂P, ¬ ballPairEvent hconn w ℓ ρ (Y ω) n := by
    let U := {v | G.dist ρ v ≤ n + 1}
    let : Fintype U := (finite_setOf_dist_le hconn ρ (n + 1)).fintype
    let : Nontrivial U := nontrivial_dist_le_succ hconn ρ n
    let : (G.induce U).LocallyFinite := fun v ↦ ((G.induce U).neighborSet v).toFinite.fintype
    have hρ : ρ ∈ U := by simp [U]
    have hU : (G.induce U).Connected := connected_induce_dist_le hconn ρ (n + 1)
    exact ae_no_pair (ℓ := fun v : U ↦ ℓ v) hU hw hm (fun v ↦ hc v)
      (fun v ↦ hpos v) hC hint hβ hconst hr hscale hlower ⟨ρ, hρ⟩
      (fun e ↦ χ (inducedDart U e)) (iIndepFun_inducedDart hind U)
      (fun e k ↦ hlaw (inducedDart U e) k)
  filter_upwards [ae_all_iff.mpr hball, ae_star_or_ball_pair hconn hw hm hC.continuousOn
    hc hpos hint hβ hconst hr hscale hlower ρ P χ hind hlaw hdeg hℓ] with ω hall halt
  refine halt.resolve_right fun h ↦ ?_
  obtain ⟨n, hn'⟩ := h.exists
  exact hall n hn'

end NonlinearVRJP
