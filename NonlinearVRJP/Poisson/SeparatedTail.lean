/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.BracketTail
public import NonlinearVRJP.Poisson.ExitIntegral
public import NonlinearVRJP.Poisson.PairLimit
import NonlinearVRJP.Poisson.LinearIntegral
import NonlinearVRJP.Poisson.TotalWeight
import NonlinearVRJP.Poisson.SeparatedWeights
import NonlinearVRJP.Construction.ClockStrongLaw
import NonlinearVRJP.Localisation.NonExplosion
import Mathlib.Tactic.FieldSimp

/-!
# The integrated estimates at distance two

For the event in Proposition 5.7 (`paper/main.tex`, lines 1374–1382 and
1435–1526), we compare the tail integral of Λ with the integral of the
reciprocal square of the weight. We control the total exit rate in time
and compare both integrals on intervals with successive endpoints u and 2u.
-/

public section

open SimpleGraph Finset Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NonlinearVRJP

open Poisson

variable {V Ω : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [G.LocallyFinite] [DecidableRel G.Adj] {hG : ∀ v, (G.neighborSet v).Nonempty}
  {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ} {ρ : V} {χ : G.Dart → ℕ → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c))
  (hc : ∀ v, c ≤ ℓ v) (hpos : ∀ v, 0 < ℓ v)
  (hC : ContDiffOn ℝ 1 w (Ici c)) (hint : IntegrableOn (fun u ↦ (w u)⁻¹) (Ici c))
  (hlower : ∀ q > 0, ∃ ε > 0, ∀ᶠ t in atTop, ε ≤ w (q * t) / w t)
  {i j : V}

local notation "X" => position hG w ℓ ρ χ
local notation "L" => localTime hG w ℓ ρ χ
local notation "A" => (∑ v, ℓ v)
local notation "W" => (fun t ↦ ∑ k, w (L k t))
local notation "Λ" => bracketIntegrand hG w ℓ ρ χ
local notation "R" => exitRate hG w ℓ ρ χ

include hconn hw hm hc hpos hC hint hlower in
/-- Both tail estimates, with path-dependent positive constants. -/
theorem exists_bracketTail_of_dist_eq_two (hχ : ∀ e k, 0 ≤ χ e k)
    (htend : Tendsto (fun n ↦ (skeleton hG w ℓ ρ χ n).time) atTop atTop)
    (havg : ∀ e, Tendsto (fun m : ℕ ↦ (∑ k ∈ range m, χ e k) / m) atTop (𝓝 1))
    (hsep : ∀ v z, G.Adj v z → totalLocalTime hG w ℓ ρ χ v = ⊤ →
      totalLocalTime hG w ℓ ρ χ z ≠ ⊤)
    (hij : G.dist i j = 2) (hlim : 0 < liminf (fun t ↦ min (L i t) (L j t) / t) atTop) :
    ∃ b > 0, ∃ B > 0, ∀ᶠ t in atTop, IntegrableOn (Λ i j) (Ioi t) ∧
      b * reciprocalTail w 2 (t + A) ≤ (∫ u in Ioi t, Λ i j u) ∧
      (∫ u in Ioi t, Λ i j u) ≤ B * reciprocalTail w 2 (t + A) := by
  have : Nonempty V := ⟨ρ⟩
  obtain ⟨ε, hε, hpair⟩ := exists_pair_weight_fraction hw hm hc hpos hχ hlower i j hlim
  obtain ⟨a, ha, hscale⟩ := hlower (1 / (Fintype.card V : ℝ)) (by positivity)
  obtain ⟨q, hq, hhalf⟩ := hlower (1 / 2) (by norm_num)
  have hW := eventually_sum_weight_ge hw hm hc hχ htend hscale
  have hshift : Tendsto (fun t : ℝ ↦ t + A) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ (eventually_ge_atTop (b - A)).mono fun _ h ↦ sub_le_iff_le_add.mp h
  have hd : Tendsto W atTop atTop := tendsto_atTop_mono' _ hW
    (((tendsto_weight_atTop hw hm hint).comp hshift).const_mul_atTop ha)
  have hi := totalLocalTime_eq_top_of_weight_lower (hG := hG) (ρ := ρ) hw hm hc hχ i hd hε
    (hpair.mono fun _ h ↦ (le_min_iff.mp h).1)
  obtain ⟨γ, hγ, hneigh⟩ := exists_neighbour_weight_bound hw hm hc hχ i hi hsep
  obtain ⟨C, hCp, hlin⟩ := eventually_integral_exitRate_le hw hm hc hpos hχ hC.continuousOn
    htend havg hsep
  have hr (u : ℝ) (hu : 0 ≤ u) (v : V) : 0 < w (L v u) :=
    hw _ ((hc v).trans (localTime_mem_Icc hw hc hχ v hu).1)
  have hR (u : ℝ) (hu : 0 ≤ u) : 0 ≤ R u := sum_nonneg fun v _ ↦ (hr u hu v).le
  let K := (2 / (w c * ε)) ^ 2
  have hwc := hw c le_rfl
  have hK : 0 < K := by unfold K; positivity
  have hbound : ∀ᶠ u in atTop, 0 ≤ Λ i j u ∧
      Λ i j u ≤ (K / a ^ 2) / w (u + A) ^ 2 * R u := by
    filter_upwards [hW, hpair, eventually_ge_atTop 0,
      hshift.eventually (eventually_ge_atTop c)] with u hwu hp hu hcu
    rw [bracketIntegrand_eq hconn hw hc hχ i j hu]
    have hl (v : V) : w c ≤ w (L v u) :=
      have h := (hc v).trans (localTime_mem_Icc hw hc hχ v hu).1
      hm le_rfl h h
    obtain ⟨hi', hj'⟩ := le_min_iff.mp hp
    have hup := bracketRate_le_of_dist_eq_two hconn (hr u hu) hij hwc hl hε hi' hj' (X u)
    refine ⟨bracketRate_nonneg hconn (hr u hu) i j _, hup.trans ?_⟩
    have he : (∑ h ∈ G.neighborFinset (X u), w (L h u)) = R u := by
      rw [Finset.sum_subtype (p := fun v ↦ v ∈ G.neighborSet (X u))
        _ (fun v ↦ G.mem_neighborFinset (X u) v)]
      rfl
    have hu' := hw _ hcu
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hK.le
      (pow_pos (mul_pos ha hu') 2) (pow_le_pow_left₀ (mul_pos ha hu').le hwu 2)) ?_).trans_eq ?_
    · exact sum_nonneg fun v _ ↦ (hr u hu v).le
    · rw [← he, mul_pow, div_div]
      congr 1
      refine sum_congr ?_ (fun _ _ ↦ rfl)
      ext
      simp
  have hA : 0 ≤ A := sum_nonneg fun v _ ↦ (hpos v).le
  have htail := eventually_integral_le_of_linear hw hm hC.continuousOn hint
    (by decide : 1 ≤ 2) hA hq hhalf (div_pos hK (pow_pos ha 2)) hCp
    (fun _ hu ↦ intervalIntegrable_bracketIntegrand hconn hw hc hχ hC htend i j hu)
    (fun _ hu ↦ intervalIntegrable_exitRate hw hc hχ hC.continuousOn htend hu) hR hlin hbound
  refine ⟨γ⁻¹, inv_pos.mpr hγ, 3 * C * (K / a ^ 2) / q ^ 2, by positivity, ?_⟩
  filter_upwards [htail, eventually_ge_atTop 0] with t h ht
  exact ⟨h.1, le_bracketTail_of_dist_eq_two hconn hw hm hc hpos hχ hC hint hij hi hγ ht
    h.1 (fun u hu ↦ hneigh u (ht.trans hu.le)), h.2⟩

include hconn hw hm hc hpos hC hint hlower in
/-- Almost sure two-sided estimates for the tail integral of Λ on the
events of Propositions 5.5 and 5.7. The powers are three at distance one
and two at distance two. The comparison constants may depend on the path. -/
theorem ae_pair_bracket_tails [Nontrivial V] (ρ : V) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (χ : G.Dart → ℕ → Ω → ℝ)
    (hind : iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∀ᵐ ω ∂P,
      let g := neighborSet_nonempty_of_connected hconn
      let Y := fun e k ↦ χ e k ω
      let T := localTime g w ℓ ρ Y
      let I := {i | totalLocalTime g w ℓ ρ Y i = ⊤}
      let F := bracketIntegrand g w ℓ ρ Y
      let bounds := fun (i j : V) (p : ℕ) ↦
        ∃ b > 0, ∃ B > 0, ∀ᶠ t in atTop, IntegrableOn (F i j) (Ioi t) ∧
          b * reciprocalTail w p (t + A) ≤ (∫ u in Ioi t, F i j u) ∧
          (∫ u in Ioi t, F i j u) ≤ B * reciprocalTail w p (t + A)
      (∀ i j : V, G.Adj i j →
        0 < liminf (fun t ↦ min (w (T i t)) (w (T j t)) / (∑ v, w (T v t))) atTop →
        bounds i j 3) ∧
      ((∀ v ∈ I, ∀ z ∈ I, v ≠ z → 2 ≤ G.dist v z) →
        ∀ i j : V, G.dist i j = 2 →
        0 < liminf (fun t ↦ min (T i t) (T j t) / t) atTop → bounds i j 2) := by
  obtain ⟨a, ha, hscale⟩ := hlower (1 / (Fintype.card V : ℝ)) (by positivity)
  filter_upwards [ae_clock_regular hconn P χ hind hlaw,
    ae_tendsto_clock_average hconn P χ hind hlaw,
    ae_tendsto_skeleton_time_of_bounded_degree hconn (Set.finite_range fun i ↦ G.degree i).bddAbove
      hw hm hc (Set.finite_range ℓ).bddAbove ρ P χ hind hlaw] with ω hω havg ht
  intro g Y T I F bounds
  constructor
  · intro i j hij hlim
    have hp (v : V) {t : ℝ} (ht' : 0 ≤ t) : 0 < w (T v t) :=
      hw _ ((hc v).trans (localTime_mem_Icc hw hc hω.1 v ht').1)
    obtain ⟨ε, hε, hpair⟩ := exists_fraction_of_liminf_pos
      (f := fun t ↦ w (T i t)) (g := fun t ↦ w (T j t)) («W» := fun t ↦ ∑ v, w (T v t))
      ((eventually_ge_atTop 0).mono fun t ht' ↦ ⟨(hp i ht').le, (hp j ht').le,
        sum_pos (fun v _ ↦ hp v ht') univ_nonempty⟩) hlim
    exact ⟨ε ^ 3, pow_pos hε _, 1 / (ε ^ 4 * a ^ 3), by positivity,
      eventually_bracketTail_of_adj hconn hw hm hc hpos hω.1 hC hint ht hij hε ha hscale
        (hpair.mono fun _ h ↦ le_min h.1 h.2)⟩
  · intro hsep i j hij hlim
    refine exists_bracketTail_of_dist_eq_two hconn hw hm hc hpos hC hint hlower hω.1 ht
      havg ?_ hij hlim
    intro v z hvz hv hz
    have h := hsep v hv z hz hvz.ne
    rw [dist_eq_one_iff_adj.mpr hvz] at h
    exact (by decide : ¬ (2 : ℕ) ≤ 1) h

end NonlinearVRJP
