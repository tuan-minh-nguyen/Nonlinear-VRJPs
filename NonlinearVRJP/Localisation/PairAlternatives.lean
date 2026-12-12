/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.ClusterComparison
import NonlinearVRJP.Localisation.LinearWeights

/-!
# Reduction of finite-graph localisation to the two pair estimates

In the proof of Theorem 5.8 (`paper/main.tex`, lines 2117–2167) we identify
the two events which must be excluded by Propositions 5.5 and 5.7. We make no
assumption about their probabilities in this reduction.
-/

public section

open SimpleGraph Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NonlinearVRJP

variable {V Ω : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ} {c β C r : ℝ}

/-- Positive lower asymptotic proportion of the time at both vertices. -/
theorem liminf_min_localTime_div_pos (hw : ∀ t, c ≤ t → 0 < w t)
    (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e k, 0 ≤ χ e k) {a : ℝ} (ha : 0 < a)
    {i j : V} (hi : ∀ᶠ t in atTop, a * t ≤ localTime hG w ℓ ρ χ i t)
    (hj : ∀ᶠ t in atTop, a * t ≤ localTime hG w ℓ ρ χ j t) :
    0 < liminf (fun t ↦ min (localTime hG w ℓ ρ χ i t) (localTime hG w ℓ ρ χ j t) / t)
      atTop := by
  let f := fun t ↦ min (localTime hG w ℓ ρ χ i t) (localTime hG w ℓ ρ χ j t) / t
  have hu : IsBoundedUnder (· ≤ ·) atTop f := by
    apply isBoundedUnder_of_eventually_le (a := 2)
    filter_upwards [eventually_ge_atTop (ℓ i), eventually_gt_atTop 0] with t ht ht'
    refine (div_le_iff₀ ht').mpr ((min_le_left _ _).trans ?_)
    rw [two_mul]
    exact (localTime_mem_Icc hw hc hχ i ht'.le).2.trans (add_le_add_left ht _)
  apply ha.trans_le
  apply le_liminf_of_le hu.isCoboundedUnder_ge
  filter_upwards [hi, hj, eventually_gt_atTop 0] with t hi' hj' ht
  exact (le_div_iff₀ ht).mpr (le_min hi' hj')

/-- Almost surely the vertex of infinite local time is unique or one of
the two events in Propositions 5.5 and 5.7 occurs. -/
theorem ae_unique_or_pair [Fintype V] [Nontrivial V] (hconn : G.Connected)
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
    (hcont : ContinuousOn w (Set.Ici c)) (hc : ∀ z, c ≤ ℓ z) (hpos : ∀ z, 0 < ℓ z)
    (hint : IntegrableOn (fun t ↦ (w t)⁻¹) (Set.Ici c))
    (hβ : 1 < β) (hC : 0 < C) (hr : 0 < r)
    (hscale : ∀ t, c ≤ t → ∀ q : ℝ, 0 < q → q ≤ r → c ≤ q * t → w (q * t) ≤ C * q ^ β * w t)
    (hlower : ∀ q > 0, ∃ ε > 0, ∀ᶠ t in atTop, ε ≤ w (q * t) / w t)
    (ρ : V) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hind : iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∀ᵐ ω ∂P,
      let g := neighborSet_nonempty_of_connected hconn
      let X := fun e k ↦ χ e k ω
      let I := {i | totalLocalTime g w ℓ ρ X i = ⊤}
      let T := localTime g w ℓ ρ X
      (∃! i, i ∈ I) ∨
      (∃ i j, G.Adj i j ∧
        0 < liminf (fun t ↦ min (w (T i t)) (w (T j t)) / (∑ k, w (T k t))) atTop) ∨
      ((∀ u ∈ I, ∀ v ∈ I, u ≠ v → 2 ≤ G.dist u v) ∧
        ∃ i j, G.dist i j = 2 ∧ 0 < liminf (fun t ↦ min (T i t) (T j t) / t) atTop) := by
  have hdeg := (Set.finite_range fun i ↦ G.degree i).bddAbove
  have hℓ := (Set.finite_range ℓ).bddAbove
  filter_upwards [ae_cluster_comparison_and_linear_growth hw hm hcont hc hpos hβ hC hr hscale
      hconn hdeg hℓ hint ρ P χ hind hlaw,
    ae_finite_nonempty_infinite_localTime hconn hdeg hw hm hint hc hℓ ρ P χ hind hlaw,
    ae_clock_regular hconn P χ hind hlaw] with ω hg hf hreg
  intro g X I T
  obtain ⟨a, ha, hlin⟩ := hg.2
  obtain ⟨u, hu⟩ := hf.2.1
  by_cases hall : ∀ v ∈ I, v = u
  · exact Or.inl ⟨u, hu, hall⟩
  right
  by_cases hadj : ∃ i ∈ I, ∃ j ∈ I, G.Adj i j
  · obtain ⟨i, hi, j, hj, hij⟩ := hadj
    exact Or.inl ⟨i, j, hij, liminf_min_weight_div_sum_pos hw hm hc hpos hreg.1 hlower ha
      hlin i hi j hj⟩
  have hsep (i) (hi : i ∈ I) (j) (hj : j ∈ I) (hne : i ≠ j) : 2 ≤ G.dist i j := by
    have h0 : G.dist i j ≠ 0 := fun h ↦ hne (hconn.dist_eq_zero_iff.mp h)
    have h1 : G.dist i j ≠ 1 := fun h ↦ hadj ⟨i, hi, j, hj, dist_eq_one_iff_adj.mp h⟩
    omega
  push Not at hall
  obtain ⟨v, hv, hvu⟩ := hall
  obtain ⟨i, hi, j, hj, hij⟩ := hf.2.2.1 {u} (Set.singleton_subset_iff.mpr hu)
    (Set.singleton_nonempty u) ⟨v, hv, hvu⟩
  have hiI : i ∈ I := (Set.singleton_subset_iff.mpr (show u ∈ I from hu)) hi
  have hij' := hsep i hiI j hj.1 (fun e ↦ hj.2 (e ▸ hi))
  exact Or.inr ⟨hsep, i, j, le_antisymm hij hij',
    liminf_min_localTime_div_pos hw hc hreg.1 ha (hlin.mono fun _ h ↦ h i hiI)
      (hlin.mono fun _ h ↦ h j hj.1)⟩

end NonlinearVRJP
