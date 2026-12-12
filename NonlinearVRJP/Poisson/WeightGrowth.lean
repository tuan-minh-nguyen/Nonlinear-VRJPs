/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.TotalWeight
import NonlinearVRJP.Localisation.LinearWeights
import NonlinearVRJP.Construction.EdgeClocks

/-!
# Growth of individual weights relative to the weight of total local time

For the variation bounds in `paper/main.tex`, lines 1208–1246 and 1530–1560,
we apply the linear lower bound of Proposition 5.11 at vertices of infinite
local time. At the other vertices the weights stay bounded.
-/

public section

open Filter SimpleGraph Finset

namespace NonlinearVRJP

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {w : ℝ → ℝ} {c : ℝ} {ℓ : V → ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ}

local notation "L" => localTime hG w ℓ ρ χ
local notation "A" => (∑ v, ℓ v)
local notation "r" => (fun k t ↦ w (L k t))

/-- From a sufficiently late time t onwards, the factor by which any one
weight increases is bounded by a constant times the factor by which the
weight of the total local time increases. -/
theorem exists_weight_growth_bound (hw : ∀ t, c ≤ t → 0 < w t)
    (hm : MonotoneOn w (Set.Ici c)) (hc : ∀ v, c ≤ ℓ v) (hpos : ∀ v, 0 < ℓ v)
    (hχ : ∀ e k, 0 ≤ χ e k)
    (hlower : ∀ q > 0, ∃ ε > 0, ∀ᶠ t in atTop, ε ≤ w (q * t) / w t)
    (htend : Tendsto (fun n ↦ (skeleton hG w ℓ ρ χ n).time) atTop atTop)
    {a : ℝ} (ha : 0 < a) (hlin : ∀ᶠ t in atTop, ∀ i,
      totalLocalTime hG w ℓ ρ χ i = ⊤ → a * t ≤ L i t) :
    ∃ C : V → ℝ, (∀ k, 0 < C k) ∧ ∀ᶠ t in atTop, ∀ u, t ≤ u → ∀ k,
      r k u * w (t + A) ≤ C k * r k t * w (u + A) := by
  have : Nonempty V := ⟨ρ⟩
  obtain ⟨b, hb, hsum⟩ := hlower (1 / Fintype.card V) (one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  obtain ⟨δ, hδ, hδ'⟩ := exists_weight_lower_bound_of_linear_localTime
    (I := {i | totalLocalTime hG w ℓ ρ χ i = ⊤}) hw hm hc hpos hχ hlower ha hlin
  have hle (k : V) (t : ℝ) (ht : 0 ≤ t) : c ≤ L k t :=
    (hc k).trans (localTime_mem_Icc hw hc hχ k ht).1
  have hshift (t : ℝ) (ht : 0 ≤ t) : c ≤ t + A :=
    (hc ρ).trans ((single_le_sum (f := ℓ) (fun v _ ↦ (hpos v).le)
      (mem_univ ρ)).trans (le_add_of_nonneg_left ht))
  have haux (k : V) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ∀ u, t ≤ u →
      r k u * w (t + A) ≤ C * r k t * w (u + A) := by
    by_cases h : totalLocalTime hG w ℓ ρ χ k = ⊤
    · refine ⟨(δ * b)⁻¹, by positivity, ?_⟩
      filter_upwards [eventually_sum_weight_ge hw hm hc hχ htend hsum, hδ',
        eventually_ge_atTop 0] with t hW hpair ht
      intro u hu
      have hWt : 0 < ∑ v, r v t :=
        sum_pos (fun v _ ↦ hw _ (hle v t ht)) univ_nonempty
      have hlo : δ * b * w (t + A) ≤ r k t := by
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left hW hδ.le).trans ((le_div_iff₀ hWt).mp (hpair k h))
      have hup : r k u ≤ w (u + A) := by
        refine hm (hle k u (ht.trans hu)) (hshift u (ht.trans hu))
          ((localTime_mem_Icc hw hc hχ k (ht.trans hu)).2.trans ?_)
        rw [add_comm]
        exact add_le_add_right (single_le_sum (f := ℓ) (fun v _ ↦ (hpos v).le) (mem_univ k)) _
      rw [mul_comm (r k u)]
      exact mul_le_mul ((le_inv_mul_iff₀ (mul_pos hδ hb)).mpr hlo) hup
        (hw _ (hle k u (ht.trans hu))).le
        ((hw _ (hshift t ht)).le.trans ((le_inv_mul_iff₀ (mul_pos hδ hb)).mpr hlo))
    · obtain ⟨M, hM⟩ := (totalLocalTime_ne_top_iff k).mp h
      have hbd := localTime_le_of_skeleton_bound (hG := hG) (ρ := ρ) hw hc hχ k
        (B := M) (fun n ↦ hM (Set.mem_range_self n))
      have hcM := (hle k 0 le_rfl).trans (hbd 0)
      have hC := div_pos (hw M hcM) (hw c le_rfl)
      refine ⟨w M / w c, hC, ?_⟩
      filter_upwards [eventually_ge_atTop 0] with t ht
      intro u hu
      have h₁ : r k u ≤ w M / w c * r k t := calc
        _ ≤ w M := hm (hle k u (ht.trans hu)) hcM (hbd u)
        _ = w M / w c * w c := (div_mul_cancel₀ _ (hw c le_rfl).ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hm le_rfl (hle k t ht) (hle k t ht)) hC.le
      exact mul_le_mul h₁ (hm (hshift t ht) (hshift u (ht.trans hu)) (add_le_add_left hu _))
        (hw _ (hshift t ht)).le ((hw _ (hle k u (ht.trans hu))).le.trans h₁)
  choose C hC hC' using haux
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_all.mpr hC'] with t ht
  exact fun u hu k ↦ ht k u hu

end NonlinearVRJP
