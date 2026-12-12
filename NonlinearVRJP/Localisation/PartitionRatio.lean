/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Choose

/-!
# Comparison of local times across a finite family of clusters

We prove the deterministic argument in Step 6 of Proposition 5.11
(paper/main.tex, lines 2063–2111). For each partition of the family into two
nonempty parts, we assume an eventual lower bound for the ratio of the local
times of some two clusters on opposite sides. The clusters may depend on
time. We compare every pair by adding one cluster at a time.
-/

public section

open Filter Finset

namespace NonlinearVRJP

variable {V T : Type*} [Preorder T] {I : Set V}

private lemma ratio_of_partition (hI : I.Finite) (f : V → ℝ)
    (hpos : ∀ j ∈ I, 0 < f j) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hcut : ∀ U : Set V, U ⊆ I → U.Nonempty → (I \ U).Nonempty →
      ∃ i ∈ U, ∃ j ∈ I \ U, δ * f j ≤ f i) (j : V) (hj : j ∈ I) :
    ∀ i ∈ I, δ ^ (I.ncard - 1) * f j ≤ f i := by
  have h : j ∈ I ∧ ∀ i ∈ I, δ ^ (I.ncard - 1) * f j ≤ f i := by
    refine hI.induction_to (C := fun S ↦ j ∈ S ∧ ∀ i ∈ S, δ ^ (S.ncard - 1) * f j ≤ f i)
      {j} (Set.singleton_subset_iff.mpr hj) (by simp) ?_
    rintro S hS ⟨hjS, ih⟩
    obtain ⟨x, hx, hxS⟩ := Set.exists_of_ssubset hS
    obtain ⟨i, hi, k, hk, hik⟩ := hcut (I \ S) Set.sdiff_subset ⟨x, hx, hxS⟩
      ⟨j, hj, fun hj' ↦ hj'.2 hjS⟩
    have hkS : k ∈ S := by
      by_contra hk'
      exact hk.2 ⟨hk.1, hk'⟩
    refine ⟨i, hi, Set.mem_insert_of_mem i hjS, ?_⟩
    have hs := hI.subset hS.1
    have hcard := (Set.ncard_pos hs).mpr ⟨j, hjS⟩
    rw [Set.ncard_insert_of_notMem hi.2 hs, Nat.add_sub_cancel]
    rintro z (rfl | hz)
    · rw [← Nat.sub_add_cancel hcard, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih k hkS) hδ.le).trans hik
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hδ.le hδ' (Nat.sub_le _ _))
        (hpos j hj).le).trans (ih z hz)
  exact h.2

/-- For all sufficiently large times, we compare all pairs with a common
positive constant, uniformly over the indices in the finite set I. -/
theorem exists_ratio_of_partition (hI : I.Finite) (hne : I.Nonempty)
    (f : T → V → ℝ) (hpos : ∀ n, ∀ i ∈ I, 0 < f n i)
    (hcut : ∀ U : Set V, U ⊆ I → U.Nonempty → (I \ U).Nonempty →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∃ i ∈ U, ∃ j ∈ I \ U, δ * f n j ≤ f n i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∀ i ∈ I, ∀ j ∈ I, ε * f n j ≤ f n i := by
  classical
  let D := {U : Set V | U ⊆ I ∧ U.Nonempty}
  have hD : D.Finite := hI.powerset.subset fun _ h ↦ h.1
  have ha (U : Set V) (hU : U ∈ D) :
      ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, (I \ U).Nonempty →
        ∃ i ∈ U, ∃ j ∈ I \ U, d * f n j ≤ f n i := by
    by_cases hu : (I \ U).Nonempty
    · obtain ⟨d, hd, hev⟩ := hcut U hU.1 hU.2 hu
      exact ⟨d, hd, hev.mono fun _ h _ ↦ h⟩
    · exact ⟨1, one_pos, Eventually.of_forall fun _ h ↦ (hu h).elim⟩
  choose! d hd hev using ha
  obtain ⟨W, hW, hmin⟩ := Set.exists_min_image D d hD ⟨I, Set.Subset.rfl, hne⟩
  let δ := min (d W) 1
  have hδ : 0 < δ := lt_min (hd W hW) one_pos
  refine ⟨δ ^ (I.ncard - 1), pow_pos hδ _, ?_⟩
  filter_upwards [(eventually_all_finite hD).mpr hev] with n hn i hi j hj
  refine ratio_of_partition hI (f n) (hpos n) hδ (min_le_right _ _) ?_ j hj i hi
  intro U hU hu hv
  obtain ⟨a, ha, b, hb, hab⟩ := hn U ⟨hU, hu⟩ hv
  have hle : δ ≤ d U := (min_le_left _ _).trans (hmin U ⟨hU, hu⟩)
  exact ⟨a, ha, b, hb, (mul_le_mul_of_nonneg_right hle (hpos n b hb.1).le).trans hab⟩

/-- For a finite family of nonnegative functions, we pass from comparisons
of individual terms to comparisons of sums. -/
theorem exists_sum_ratio_of_pair (hI : I.Finite) (hne : I.Nonempty)
    (f : T → V → ℝ) (hpos : ∀ᶠ n in atTop, ∀ i ∈ I, 0 ≤ f n i)
    (hpair : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∀ i ∈ I, ∀ j ∈ I, ε * f n j ≤ f n i) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop, ∀ U W : Finset V, (U : Set V) ⊆ I →
      (W : Set V) ⊆ I → U.Nonempty → γ * (∑ j ∈ W, f n j) ≤ ∑ i ∈ U, f n i := by
  obtain ⟨ε, hε, hev⟩ := hpair
  have hc : (0 : ℝ) < I.ncard := Nat.cast_pos.mpr (hne.ncard_pos hI)
  refine ⟨ε / I.ncard, div_pos hε hc, ?_⟩
  filter_upwards [hev, hpos] with n hn hp U W hU hW h
  obtain ⟨i, hi⟩ := h
  have hcard : W.card ≤ I.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hW hI
  rw [div_mul_eq_mul_div, div_le_iff₀ hc, mul_comm _ (I.ncard : ℝ), Finset.mul_sum]
  calc
    ∑ j ∈ W, ε * f n j ≤ ∑ _j ∈ W, f n i :=
      sum_le_sum fun j hj ↦ hn i (hU hi) j (hW hj)
    _ = W.card * f n i := by rw [sum_const, nsmul_eq_mul]
    _ ≤ I.ncard * ∑ j ∈ U, f n j :=
      mul_le_mul (Nat.cast_le.mpr hcard) (single_le_sum
        (fun k hk ↦ hp k (hU hk)) hi) (hp i (hU hi)) hc.le

/-- We compare the sums over any two subsets, provided the subset on the
right is nonempty. The constant is uniform over the choice of subsets. -/
theorem exists_sum_ratio_of_partition (hI : I.Finite) (hne : I.Nonempty)
    (f : T → V → ℝ) (hpos : ∀ n, ∀ i ∈ I, 0 < f n i)
    (hcut : ∀ U : Set V, U ⊆ I → U.Nonempty → (I \ U).Nonempty →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∃ i ∈ U, ∃ j ∈ I \ U, δ * f n j ≤ f n i) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop, ∀ U W : Finset V, (U : Set V) ⊆ I →
      (W : Set V) ⊆ I → U.Nonempty → γ * (∑ j ∈ W, f n j) ≤ ∑ i ∈ U, f n i :=
  exists_sum_ratio_of_pair hI hne f (Eventually.of_forall fun n i hi ↦ (hpos n i hi).le)
    (exists_ratio_of_partition hI hne f hpos hcut)

end NonlinearVRJP
