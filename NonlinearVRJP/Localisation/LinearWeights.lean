/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.LocalTime
public import Mathlib.Order.LiminfLimsup

/-!
# Relative weights at vertices with linearly growing local times

For Theorem 5.8 (`paper/main.tex`, lines 2137–2152), we compare the weight at
a vertex with the sum over the finite graph. For large enough times `t`, all
local times are at most `2 * t`. At the vertices where we have a lower bound
`a * t` on the local time, we apply the lower scaling condition at ratio `a / 2`.
-/

public section

open SimpleGraph Finset Filter

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] [Fintype V] [Nonempty V]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ} {ρ : V}
  {χ : G.Dart → ℕ → ℝ} {c a : ℝ} {I : Set V}

local notation "L" => localTime hG w ℓ ρ χ

variable (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
  (hc : ∀ v, c ≤ ℓ v) (hpos : ∀ v, 0 < ℓ v) (hχ : ∀ e k, 0 ≤ χ e k)
  (hw_lower : ∀ q > 0, ∃ ε > 0, ∀ᶠ t in atTop, ε ≤ w (q * t) / w t)
  (ha : 0 < a) (hlin : ∀ᶠ t in atTop, ∀ i ∈ I, a * t ≤ localTime hG w ℓ ρ χ i t)

include hw hm hc hpos hχ hw_lower ha hlin

/-- For all sufficiently large times, each vertex of `I` carries at least
a fixed positive proportion of the sum of the weights. -/
theorem exists_weight_lower_bound_of_linear_localTime :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ t in atTop, ∀ i ∈ I, b ≤ w (L i t) / (∑ j, w (L j t)) := by
  obtain ⟨ε, hε, hscale⟩ := hw_lower (a / 2) (half_pos ha)
  have hcard : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h₂ : Tendsto (fun t : ℝ ↦ 2 * t) atTop atTop := tendsto_id.const_mul_atTop two_pos
  have hₐ : Tendsto (fun t : ℝ ↦ a * t) atTop atTop := tendsto_id.const_mul_atTop ha
  refine ⟨ε / Fintype.card V, div_pos hε hcard, ?_⟩
  filter_upwards [hlin, eventually_ge_atTop (∑ j, ℓ j), eventually_ge_atTop (0 : ℝ),
      h₂.eventually hscale, h₂.eventually (eventually_ge_atTop c),
      hₐ.eventually (eventually_ge_atTop c)] with t hlt hsum ht hs ht₂ hta
  have hL (j : V) := localTime_mem_Icc (hG := hG) (ρ := ρ) hw hc hχ j ht
  have hcL (j : V) : c ≤ L j t := (hc j).trans (hL j).1
  have hW : 0 < ∑ j, w (L j t) := sum_pos (fun j _ ↦ hw _ (hcL j)) univ_nonempty
  have hupper : (∑ j, w (L j t)) ≤ Fintype.card V * w (2 * t) := by
    calc
      _ ≤ ∑ _j : V, w (2 * t) := by
        refine sum_le_sum fun j _ ↦ hm (hcL j) ht₂ ((hL j).2.trans ?_)
        have hj := (single_le_sum (f := ℓ) (fun k _ ↦ (hpos k).le) (mem_univ j)).trans hsum
        rw [two_mul]
        exact add_le_add_left hj _
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hlow : ε * w (2 * t) ≤ w (a * t) := by
    have h := (le_div_iff₀ (hw _ ht₂)).mp hs
    rwa [show a / 2 * (2 * t) = a * t by ring] at h
  intro i hi
  rw [le_div_iff₀ hW]
  refine (mul_le_mul_of_nonneg_left hupper (div_pos hε hcard).le).trans ?_
  rw [← mul_assoc, div_mul_cancel₀ _ hcard.ne']
  exact hlow.trans (hm hta (hcL i) (hlt i hi))

/-- For any two vertices of `I`, the smaller of their weights, divided by the
sum of all weights, has a strictly positive limit inferior. -/
theorem liminf_min_weight_div_sum_pos (i : V) (hi : i ∈ I) (j : V) (hj : j ∈ I) :
    0 < liminf (fun t ↦ min (w (L i t)) (w (L j t)) / (∑ k, w (L k t))) atTop := by
  obtain ⟨b, hb, hb'⟩ :=
    exists_weight_lower_bound_of_linear_localTime hw hm hc hpos hχ hw_lower ha hlin
  have hpair : ∀ᶠ t in atTop, min (w (L i t)) (w (L j t)) / (∑ k, w (L k t)) ∈
      Set.Icc b 1 := by
    filter_upwards [hb', eventually_ge_atTop (0 : ℝ)] with t hbₜ ht
    have hp (k : V) : 0 < w (L k t) :=
      hw _ ((hc k).trans (localTime_mem_Icc hw hc hχ k ht).1)
    have hW : 0 < ∑ k, w (L k t) := sum_pos (fun k _ ↦ hp k) univ_nonempty
    constructor
    · rw [← min_div_div_right hW.le]
      exact le_min (hbₜ i hi) (hbₜ j hj)
    · exact (div_le_one hW).mpr ((min_le_left _ _).trans
        (single_le_sum (fun k _ ↦ (hp k).le) (mem_univ i)))
  exact hb.trans_le (le_liminf_of_le
    (isBoundedUnder_of_eventually_le (hpair.mono fun _ h ↦ h.2)).isCoboundedUnder_ge
    (hpair.mono fun _ h ↦ h.1))

end NonlinearVRJP
