/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.NeighbourLower
import NonlinearVRJP.Localisation.ClusterTimes
import NonlinearVRJP.Construction.LocalTime

/-!
# Proportions of the local time in each cluster

For Lemma 5.10(b), `paper/main.tex`, lines 1742–1743 and 1768–1771, we
compare along paths within any finite connected set of vertices of infinite
local time. The lower bound is uniform over sets of at most `D` vertices.
On a finite graph we can take `D` to be the number of vertices.
-/

public section

noncomputable section

open SimpleGraph Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NonlinearVRJP

variable {V Ω : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ z, (G.neighborSet z).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ} {c β C r d ε : ℝ}
  (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
  (hc : ∀ z, c ≤ ℓ z) (hpos : ∀ z, 0 < ℓ z)
  (hβ : 1 < β) (hC : 0 < C) (hr : 0 < r)
  (hscale : ∀ t, c ≤ t → ∀ q : ℝ, 0 < q → q ≤ r → c ≤ q * t →
    w (q * t) ≤ C * q ^ β * w t)

include hw hm hc hpos hβ hC hr hscale in
/-- At all sufficiently large times each vertex of the cluster accounts
for at least the fraction `γ` of the sum over the cluster. -/
theorem exists_cluster_localTime_lower_bound [Nontrivial V] (hconn : G.Connected)
    (hdeg : BddAbove (Set.range fun i ↦ G.degree i)) (hℓ : BddAbove (Set.range ℓ))
    (ρ : V) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hind : iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)
    (D : ℕ) (hD : 0 < D) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᵐ ω ∂P,
      let g := neighborSet_nonempty_of_connected hconn
      let X := fun e k ↦ χ e k ω
      ∀ U : Finset V, U.card ≤ D → (G.induce (U : Set V)).Preconnected →
        (∀ i ∈ U, totalLocalTime g w ℓ ρ X i = ⊤) →
        (∀ᶠ n in atTop, ∀ i ∈ U,
          γ * (∑ j ∈ U, (skeleton g w ℓ ρ X n).localTime j) ≤
            (skeleton g w ℓ ρ X n).localTime i) ∧
        ∀ᶠ t in atTop, ∀ i ∈ U,
          γ * (∑ j ∈ U, localTime g w ℓ ρ X j t) ≤ localTime g w ℓ ρ X i t := by
  obtain ⟨ε, hε, he⟩ := exists_neighbour_localTime_lower_bound hw hm hc hpos hβ hC hr hscale
    hconn hdeg hℓ ρ P χ hind hlaw
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  let γ := (min ε 1) ^ D / D
  refine ⟨γ, by unfold γ; positivity, ?_⟩
  filter_upwards [he, ae_clock_regular hconn P χ hind hlaw] with ω hω hreg
  intro g X U hd hU htop
  have bound (f : V → ℝ) (hf : ∀ i, 0 ≤ f i)
      (h : ∀ i ∈ U, ε * (∑ j : G.neighborSet i, f j) ≤ f i) (i : V) (hi : i ∈ U) :
      γ * (∑ j ∈ U, f j) ≤ f i := by
    unfold γ
    rw [div_mul_eq_mul_div, div_le_iff₀ hD', mul_comm (f i)]
    exact cluster_sum_le_of_card_le hU hf hε h hd hi
  constructor
  · have hn := (eventually_all_finset U).mpr fun i hi ↦ (hω i (htop i hi)).1
    filter_upwards [hn] with n h
    exact bound _ (fun i ↦ (hpos i).le.trans
      ((admissible_skeleton (hG := g) (ρ := ρ) hw hc hreg.1 n).2 i)) h
  · have ht := (eventually_all_finset U).mpr fun i hi ↦ (hω i (htop i hi)).2
    filter_upwards [ht, eventually_ge_atTop (0 : ℝ)] with t h ht'
    exact bound _ (fun i ↦ (hpos i).le.trans
      (localTime_mem_Icc (hG := g) (ρ := ρ) hw hc hreg.1 i ht').1) h

end NonlinearVRJP
