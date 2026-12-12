/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.BracketProcess
public import NonlinearVRJP.Poisson.ReciprocalTail
import NonlinearVRJP.Poisson.TotalWeight
import NonlinearVRJP.Poisson.OccupationBound
import NonlinearVRJP.Poisson.ShiftedTail
import Mathlib.Tactic.FieldSimp

/-!
# Integrals of the carré du champ

We prove both tail estimates in the proof of Proposition 5.5
(`paper/main.tex`, lines 1108–1144) for the function Λ in Proposition 5.1(a).
The identification of its integral with the predictable quadratic variation
is a separate assertion. For vertices at distance two the lower estimate
uses the square of the weight (lines 1440–1453).
-/

public section

open Finset Filter MeasureTheory Set

namespace NonlinearVRJP

open Poisson

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [G.LocallyFinite] [DecidableRel G.Adj] {hG : ∀ v, (G.neighborSet v).Nonempty}
  {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ} {ρ : V} {χ : G.Dart → ℕ → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c))
  (hc : ∀ v, c ≤ ℓ v) (hpos : ∀ v, 0 < ℓ v) (hχ : ∀ e n, 0 ≤ χ e n)
  (hC : ContDiffOn ℝ 1 w (Ici c)) (hint : IntegrableOn (fun u ↦ (w u)⁻¹) (Ici c))
  {i j : V}

local notation "X" => position hG w ℓ ρ χ
local notation "L" => localTime hG w ℓ ρ χ
local notation "A" => (∑ i, ℓ i)
local notation "W" => (fun t ↦ ∑ k, w (L k t))
local notation "Λ" => bracketIntegrand hG w ℓ ρ χ

include hconn hw hm hc hpos hχ hC hint

/-- For adjacent vertices we bound the integral on the event where both
weights are eventually at least a fraction ε of the total weight. -/
theorem eventually_bracketTail_of_adj
    (htend : Tendsto (fun n ↦ (skeleton hG w ℓ ρ χ n).time) atTop atTop)
    (hij : G.Adj i j) {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a)
    (hscale : ∀ᶠ s in atTop, a ≤ w (1 / (Fintype.card V : ℝ) * s) / w s)
    (hpair : ∀ᶠ t in atTop, ε * W t ≤ min (w (L i t)) (w (L j t))) :
    ∀ᶠ t in atTop, IntegrableOn (Λ i j) (Ioi t) ∧
      ε ^ 3 * reciprocalTail w 3 (t + A) ≤ (∫ u in Ioi t, Λ i j u) ∧
      (∫ u in Ioi t, Λ i j u) ≤ 1 / (ε ^ 4 * a ^ 3) * reciprocalTail w 3 (t + A) := by
  have hW := eventually_sum_weight_ge hw hm hc hχ htend hscale
  have hshift : Tendsto (fun t : ℝ ↦ t + A) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ (eventually_ge_atTop (b - A)).mono fun _ h ↦ sub_le_iff_le_add.mp h
  have hd : Tendsto W atTop atTop := tendsto_atTop_mono' _ hW
    (((tendsto_weight_atTop hw hm hint).comp hshift).const_mul_atTop ha)
  have hi := totalLocalTime_eq_top_of_weight_lower (hG := hG) (ρ := ρ) hw hm hc hχ i hd hε
    (hpair.mono fun _ h ↦ (le_min_iff.mp h).1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hW.and hpair)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 0,
    hshift.eventually (eventually_ge_atTop c)] with t ht ht0 hta
  have hmeas := aestronglyMeasurable_bracketIntegrand hconn hw hc hχ hC htend i j ht0
  have hbounds (u : ℝ) (hu : t < u) :
      (0 ≤ Λ i j u ∧ Λ i j u ≤ 1 / (ε ^ 4 * a ^ 3) / w (u + A) ^ 3) ∧
      (if X u = i then ε ^ 3 / w (L i u) ^ 3 else 0) ≤ Λ i j u := by
    have hu0 := ht0.trans hu.le
    obtain ⟨hl, hmin⟩ := hN u (ht.trans hu.le)
    obtain ⟨hi', hj'⟩ := le_min_iff.mp hmin
    have hr (v) : 0 < w (L v u) := hw _ ((hc v).trans (localTime_mem_Icc hw hc hχ v hu0).1)
    rw [bracketIntegrand_eq hconn hw hc hχ i j hu0]
    refine ⟨⟨bracketRate_nonneg hconn hr i j _, ?_⟩, ?_⟩
    · refine (bracketRate_le_of_adj_of_mul_le hconn hr hij hε hi' hj' _).trans ?_
      have hp := hw _ (hta.trans (add_le_add_left hu.le A))
      rw [div_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos ha hp).le hl 3) (by positivity)
    · split
      next he => rw [he]; exact le_bracketRate_of_adj_of_mul_le hconn hr hij hε hi'
      next => exact bracketRate_nonneg hconn hr i j _
  obtain ⟨hInt, hup⟩ := integral_le_mul_reciprocalTail hw hm hC.continuousOn hint
    (show 1 ≤ 3 by decide) hta (by positivity : 0 < 1 / (ε ^ 4 * a ^ 3)) hmeas
    (fun u hu ↦ (hbounds u hu).1)
  exact ⟨hInt, mul_reciprocalTail_le_integral_of_occupation hw hm hc hpos hχ hC.continuousOn
    hint i hi (by decide : 0 < 3) ht0 (pow_pos hε 3) hInt (fun u hu ↦ (hbounds u hu).2), hup⟩

/-- At distance two we only need a bound on the sum over the neighbours
of the first endpoint for this lower estimate. -/
theorem le_bracketTail_of_dist_eq_two (hij : G.dist i j = 2)
    (hi : totalLocalTime hG w ℓ ρ χ i = ⊤)
    {γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t) (hInt : IntegrableOn (Λ i j) (Ioi t))
    (hs : ∀ u, t < u → ∑ h ∈ G.neighborFinset i, w (L h u) ≤ γ) :
    γ⁻¹ * reciprocalTail w 2 (t + A) ≤ ∫ u in Ioi t, Λ i j u := by
  refine mul_reciprocalTail_le_integral_of_occupation hw hm hc hpos hχ hC.continuousOn hint
    i hi (by decide : 0 < 2) ht (inv_pos.mpr hγ) hInt ?_
  intro u hu
  have hr (v) : 0 < w (L v u) :=
    hw _ ((hc v).trans (localTime_mem_Icc hw hc hχ v (ht.trans hu.le)).1)
  rw [bracketIntegrand_eq hconn hw hc hχ i j (ht.trans hu.le)]
  split
  next he =>
    have hne : i ≠ j := fun h ↦ by simp [h] at hij
    rw [he, ← one_div, div_div]
    refine le_bracketRate_of_ne hconn hr hne hγ ?_
    convert hs u hu using 1
    refine sum_congr ?_ (fun _ _ ↦ rfl)
    ext
    simp
  next => exact bracketRate_nonneg hconn hr i j _

end NonlinearVRJP
