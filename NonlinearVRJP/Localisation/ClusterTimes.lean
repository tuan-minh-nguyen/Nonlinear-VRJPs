/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Comparing the local times within a cluster

We prove the deterministic comparison in `paper/main.tex`, lines 1742–1743
and 1768–1771. Given the lower bound at each vertex by a multiple of the sum
over its neighbours, we iterate the bound along paths in the cluster. We
then sum over the possible endpoints.
-/

public section

open SimpleGraph

namespace NonlinearVRJP

private lemma walk_mul_le {W : Type*} {H : SimpleGraph W} {a : ℝ} (ha : 0 ≤ a)
    (F : W → ℝ) (hedge : ∀ i j, H.Adj i j → a * F j ≤ F i)
    {i j : W} (p : H.Walk i j) : a ^ p.length * F j ≤ F i := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [Walk.length_cons, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih ha).trans (hedge _ _ h)

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {U : Finset V} {f : V → ℝ} {ε : ℝ}

/-- We compare any two vertices in the same finite cluster by iterating the
neighbour bound along a path in the induced graph. -/
theorem cluster_pair_le (hU : (G.induce (U : Set V)).Preconnected)
    (hf : ∀ i, 0 ≤ f i) (hε : 0 < ε)
    (h : ∀ i ∈ U, ε * (∑ j : G.neighborSet i, f j) ≤ f i)
    {i j : V} (hi : i ∈ U) (hj : j ∈ U) :
    (min ε 1) ^ U.card * f j ≤ f i := by
  have ha : 0 ≤ min ε 1 := le_min hε.le zero_le_one
  have hedge (u v : (U : Set V)) (huv : (G.induce (U : Set V)).Adj u v) :
      min ε 1 * f v ≤ f u := by
    have hs : f v ≤ ∑ j : G.neighborSet u, f j :=
      Finset.single_le_sum (f := fun j : G.neighborSet u ↦ f j)
        (fun j _ ↦ hf j) (Finset.mem_univ ⟨v, huv⟩)
    exact (mul_le_mul (min_le_left _ _) hs (hf v) hε.le).trans (h u u.2)
  obtain ⟨p, hp⟩ := hU.exists_isPath ⟨i, hi⟩ ⟨j, hj⟩
  have hlen : p.length < U.card := by
    exact hp.length_lt.trans_le (Fintype.card_coe U).le
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha (min_le_right _ _) hlen.le)
    (hf j)).trans (walk_mul_le ha (fun v ↦ f v.val) hedge p)

/-- If the cluster has at most `d` vertices, the same comparison with its
total mass holds uniformly over all such clusters. -/
theorem cluster_sum_le_of_card_le (hU : (G.induce (U : Set V)).Preconnected)
    (hf : ∀ i, 0 ≤ f i) (hε : 0 < ε)
    (h : ∀ i ∈ U, ε * (∑ j : G.neighborSet i, f j) ≤ f i)
    {d : ℕ} (hd : U.card ≤ d) {i : V} (hi : i ∈ U) :
    (min ε 1) ^ d * ∑ j ∈ U, f j ≤ d * f i := by
  have hpow := pow_le_pow_of_le_one (le_min hε.le zero_le_one) (min_le_right ε 1) hd
  rw [Finset.mul_sum]
  calc
    ∑ j ∈ U, (min ε 1) ^ d * f j ≤ ∑ _j ∈ U, f i :=
      Finset.sum_le_sum fun j hj ↦ (mul_le_mul_of_nonneg_right hpow (hf j)).trans
        (cluster_pair_le hU hf hε h hi hj)
    _ = U.card * f i := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ d * f i := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (hf i)

/-- For a fixed cluster `U`, we may take `d` equal to the cardinality of `U`. -/
theorem cluster_sum_le (hU : (G.induce (U : Set V)).Preconnected)
    (hf : ∀ i, 0 ≤ f i) (hε : 0 < ε)
    (h : ∀ i ∈ U, ε * (∑ j : G.neighborSet i, f j) ≤ f i)
    {i : V} (hi : i ∈ U) :
    (min ε 1) ^ U.card * ∑ j ∈ U, f j ≤ U.card * f i :=
  cluster_sum_le_of_card_le hU hf hε h le_rfl hi

end NonlinearVRJP
