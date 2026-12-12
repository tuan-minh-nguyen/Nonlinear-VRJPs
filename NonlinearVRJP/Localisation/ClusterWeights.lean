/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# Weight comparison within a cluster

In Lemma 5.10(d) (`paper/main.tex`, lines 1748–1751 and 1795–1805), `U` is a
cluster and `T` is its intersection with the neighbours of the vertex in question.
The estimate holds for every nonempty subset `T` of `U`. For the upper bound we
only need a bound on the cardinality of `T`.
-/

public section

open Finset Filter

namespace NonlinearVRJP

variable {V : Type*} {w : ℝ → ℝ} {c γ : ℝ} {d : ℕ}

private theorem cluster_weight_bounds_of_card (hd : 0 < d) (hγ : 0 < γ)
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
    (hlower : ∃ ε > 0, ∀ᶠ t in atTop, ε ≤ w (γ * t) / w t) :
    ∃ c₃ > 0, ∃ c₄ > 0, ∃ M : ℝ, ∀ U T : Finset V, T.card ≤ d → T ⊆ U → T.Nonempty →
      ∀ x : V → ℝ, (∀ i ∈ U, c ≤ x i) → (∀ i ∈ U, γ * (∑ j ∈ U, x j) ≤ x i) →
      M ≤ ∑ j ∈ U, x j → c₃ * w (∑ j ∈ U, x j) ≤ ∑ i ∈ T, w (x i) ∧
        (∑ i ∈ T, w (x i)) ≤ c₄ * w (∑ j ∈ U, x j) := by
  obtain ⟨ε, hε, h⟩ := hlower
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨ε, hε, d, Nat.cast_pos.mpr hd, max N (max 0 (c / γ)), ?_⟩
  intro U T hcard hsub hne x hc hratio hM
  let L := ∑ j ∈ U, x j
  obtain ⟨hLN, hL0, hLc⟩ := ((max_le_iff.mp hM).imp_right max_le_iff.mp)
  have hγL : c ≤ γ * L := (div_le_iff₀' hγ).mp hLc
  have hpos (i : V) (hi : i ∈ U) : 0 ≤ x i :=
    (mul_nonneg hγ.le hL0).trans (hratio i hi)
  have hle (i : V) (hi : i ∈ U) : x i ≤ L := single_le_sum hpos hi
  obtain ⟨u, hu⟩ := hne
  have hcL := (hc u (hsub hu)).trans (hle u (hsub hu))
  have hwL := hw L hcL
  constructor
  · refine ((le_div_iff₀ hwL).mp (hN L hLN)).trans ?_
    refine (hm hγL (hc u (hsub hu)) (hratio u (hsub hu))).trans ?_
    exact single_le_sum (f := fun i ↦ w (x i)) (fun i hi ↦ (hw _ (hc i (hsub hi))).le) hu
  · refine (sum_le_sum (g := fun _ ↦ w L) fun i hi ↦
      hm (hc i (hsub hi)) hcL (hle i (hsub hi))).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hwL.le

/-- A lower bound on the fraction of total local time at each vertex is
sufficient for the two deterministic weight bounds of Lemma 5.10(d). -/
theorem exists_cluster_weight_bounds (hd : 0 < d) (hγ : 0 < γ)
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
    (hlower : ∃ ε > 0, ∀ᶠ t in atTop, ε ≤ w (γ * t) / w t) :
    ∃ c₃ > 0, ∃ c₄ > 0, ∃ M : ℝ, ∀ U T : Finset V, U.card ≤ d → T ⊆ U → T.Nonempty →
      ∀ x : V → ℝ, (∀ i ∈ U, c ≤ x i) → (∀ i ∈ U, γ * (∑ j ∈ U, x j) ≤ x i) →
      M ≤ ∑ j ∈ U, x j → c₃ * w (∑ j ∈ U, x j) ≤ ∑ i ∈ T, w (x i) ∧
        (∑ i ∈ T, w (x i)) ≤ c₄ * w (∑ j ∈ U, x j) := by
  obtain ⟨a, ha, b, hb, M, h⟩ := cluster_weight_bounds_of_card (V := V) hd hγ hw hm hlower
  exact ⟨a, ha, b, hb, M, fun U T hU hT ↦ h U T ((card_le_card hT).trans hU) hT⟩

/-- The estimate holds eventually for real times or jump indices. We may
take `d` to be a degree bound when `T` consists of the neighbours in `U`. -/
theorem exists_eventually_cluster_weight_bounds {ι : Type*} [Preorder ι]
    (hd : 0 < d) (hγ : 0 < γ)
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
    (hlower : ∃ ε > 0, ∀ᶠ t in atTop, ε ≤ w (γ * t) / w t) :
    ∃ c₃ > 0, ∃ c₄ > 0, ∀ U T : Finset V, T.card ≤ d → T ⊆ U → T.Nonempty →
      ∀ x : ι → V → ℝ, (∀ i ∈ U, ∀ᶠ t in atTop, c ≤ x t i) →
      (∀ i ∈ U, ∀ᶠ t in atTop, γ * (∑ j ∈ U, x t j) ≤ x t i) →
      Tendsto (fun t ↦ ∑ j ∈ U, x t j) atTop atTop →
      ∀ᶠ t in atTop, c₃ * w (∑ j ∈ U, x t j) ≤ ∑ i ∈ T, w (x t i) ∧
        (∑ i ∈ T, w (x t i)) ≤ c₄ * w (∑ j ∈ U, x t j) := by
  obtain ⟨a, ha, b, hb, M, h⟩ := cluster_weight_bounds_of_card (V := V) hd hγ hw hm hlower
  refine ⟨a, ha, b, hb, ?_⟩
  intro U T hcard hsub hne x hc hratio hdiv
  filter_upwards [(eventually_all_finset U).mpr hc, (eventually_all_finset U).mpr hratio,
    hdiv.eventually (eventually_ge_atTop M)] with t hct hrt ht
  exact h U T hcard hsub hne (x t) hct hrt ht

end NonlinearVRJP
