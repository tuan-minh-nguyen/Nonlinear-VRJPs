/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.Potential
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Bounds on the differences of the solutions of the Poisson equation

We prove the bounds on κ in Lemmas 5.4 and 5.6 (paper/main.tex, lines
877–878, 996–1000 and 1291–1300). We write r for the rates and W for their
sum. At the two endpoints i and j, we express the sum of the weighted
differences of the potential over the neighbours by the Poisson equation.
By the maximum principle, the summands have the same sign. For vertices
at distance two, we compare both endpoints with a common neighbour.
-/

@[expose] public section

noncomputable section

open SimpleGraph Finset

namespace NonlinearVRJP.Poisson

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (hconn : G.Connected) {r : V → ℝ} (hr : ∀ v, 0 < r v) {i j m : V} {b γ : ℝ}

local notation "u" => potential hconn hr
local notation "W" => ∑ v, r v

private lemma sum_mul_potential_sub (hij : i ≠ j) :
    r j * ∑ s ∈ G.neighborFinset j, r s * (u i j s - u i j j) = 1 := by
  simpa [gen, hij.symm] using weighted_gen_potential hconn hr i j j

/-- We estimate one summand in the equation at the minimum. -/
theorem potential_sub_right_le (hij : i ≠ j) (hjm : G.Adj j m) :
    u i j m - u i j j ≤ 1 / (r j * r m) := by
  rw [le_div_iff₀' (mul_pos (hr j) (hr m)), mul_assoc, ← sum_mul_potential_sub hconn hr hij]
  refine mul_le_mul_of_nonneg_left ?_ (hr j).le
  exact single_le_sum (f := fun s ↦ r s * (u i j s - u i j j))
    (fun s _ ↦ mul_nonneg (hr s).le (sub_nonneg.mpr (right_le_potential hconn hr i j s)))
    ((G.mem_neighborFinset _ _).mpr hjm)

/-- We interchange the endpoints for the corresponding estimate at the maximum. -/
theorem potential_left_sub_le (hij : i ≠ j) (him : G.Adj i m) :
    u i j i - u i j m ≤ 1 / (r i * r m) := by
  have h := potential_sub_right_le hconn hr hij.symm him
  rw [potential_swap hconn hr i j m, potential_swap hconn hr i j i, neg_sub_neg] at h
  exact h

/-- For adjacent vertices we can take the other endpoint as the neighbour. -/
theorem potential_sub_le_of_adj (hij : G.Adj i j) :
    u i j i - u i j j ≤ 1 / (r i * r j) :=
  potential_left_sub_le hconn hr hij.ne hij

/-- The potential difference between the two endpoints at distance two.
Here b is any positive lower bound for the rates. -/
theorem potential_sub_le_of_dist_eq_two (hij : G.dist i j = 2)
    (hb : 0 < b) (hl : ∀ v, b ≤ r v) :
    u i j i - u i j j ≤ 2 / (b * min (r i) (r j)) := by
  have hd : G.edist i j = 2 := by
    rw [← (hconn.preconnected i j).coe_dist_eq_edist, hij]
    norm_num
  obtain ⟨hne, -, m, hm⟩ := edist_eq_two_iff.mp hd
  obtain ⟨hi, hj⟩ := G.mem_commonNeighbors.mp hm
  have aux (v : V) (hv : min (r i) (r j) ≤ r v) :
      1 / (r v * r m) ≤ 1 / (b * min (r i) (r j)) := by
    rw [mul_comm (r v)]
    exact one_div_le_one_div_of_le (mul_pos hb (lt_min (hr i) (hr j)))
      (mul_le_mul (hl m) hv (lt_min (hr i) (hr j)).le (hr m).le)
  have h₁ := (potential_left_sub_le hconn hr hne hi).trans (aux i (min_le_left _ _))
  have h₂ := (potential_sub_right_le hconn hr hne hj).trans (aux j (min_le_right _ _))
  have h := add_le_add h₁ h₂
  rw [sub_add_sub_cancel, ← add_div, one_add_one_eq_two] at h
  exact h

/-- At the minimum we bound each difference from above by the difference
between the endpoints. -/
theorem le_potential_sub (hij : i ≠ j) :
    1 / (r j * ∑ s ∈ G.neighborFinset j, r s) ≤ u i j i - u i j j := by
  have := nontrivial_of_ne i j hij
  have hn := (G.neighborFinset_nonempty j).mpr (hconn.preconnected.not_isIsolated j)
  have hp := sum_pos (fun s _ ↦ hr s) hn
  rw [div_le_iff₀' (mul_pos (hr j) hp), ← sum_mul_potential_sub hconn hr hij, mul_assoc,
    sum_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
    (sub_le_sub (potential_le_left hconn hr i j s) le_rfl) (hr s).le) (hr j).le

/-- A bound on the total rate at the neighbours of i suffices for the
lower bound on the sum of the absolute differences. -/
theorem le_sum_abs_sub_potential (hij : i ≠ j) (hγ : 0 < γ)
    (hs : ∑ s ∈ G.neighborFinset i, r s ≤ γ) :
    1 / (γ * r i) ≤ ∑ s ∈ G.neighborFinset i, |u i j i - u i j s| := by
  rw [div_le_iff₀' (mul_pos hγ (hr i)), mul_comm γ, mul_assoc, mul_sum,
    ← sum_mul_potential_sub hconn hr hij.symm]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun s h ↦ ?_) (hr i).le
  rw [potential_swap hconn hr i j s, potential_swap hconn hr i j i, neg_sub_neg]
  have hs' : r s ≤ γ := (single_le_sum (f := r) (fun v _ ↦ (hr v).le) h).trans hs
  exact mul_le_mul hs' (le_abs_self _) (sub_nonneg.mpr (potential_le_left hconn hr i j s)) hγ.le

/-- The quantity κ in paper/main.tex, lines 877–878. The last two arguments
are the vertices k and h, in this order. -/
def kappa (i j k h : V) : ℝ :=
  (hit hconn hr i k - hit hconn hr i h) - (hit hconn hr j k - hit hconn hr j h)

local notation "κ" => kappa hconn hr

omit [DecidableEq V] [DecidableRel G.Adj] in
include hconn hr in
private lemma total_rate_pos : 0 < W := by
  have := hconn.nonempty
  exact sum_pos (fun v _ ↦ hr v) univ_nonempty

theorem kappa_eq_sum_mul_sub_potential (i j k h : V) :
    κ i j k h = W * (u i j k - u i j h) := by
  rw [kappa, potential, potential, ← sub_div, mul_div_cancel₀ _ (total_rate_pos hconn hr).ne']
  ring

theorem abs_kappa_eq_sum_mul_abs_sub_potential (i j k h : V) :
    |κ i j k h| = W * |u i j k - u i j h| := by
  rw [kappa_eq_sum_mul_sub_potential, abs_mul, abs_of_pos (total_rate_pos hconn hr)]

/-- Lemma 5.4, line 999, with constant one. -/
theorem abs_kappa_le_of_adj (hij : G.Adj i j) (k h : V) :
    |κ i j k h| ≤ W / (r i * r j) := by
  rw [abs_kappa_eq_sum_mul_abs_sub_potential]
  refine (mul_le_mul_of_nonneg_left ((abs_sub_potential_le hconn hr i j k h).trans
    (potential_sub_le_of_adj hconn hr hij)) (total_rate_pos hconn hr).le).trans_eq ?_
  rw [← mul_div_assoc, mul_one]

/-- Lemma 5.4, line 1000. We only need distinct endpoints for this bound. -/
theorem le_abs_kappa (hij : i ≠ j) :
    W / (r j * ∑ s ∈ G.neighborFinset j, r s) ≤ |κ i j i j| := by
  rw [abs_kappa_eq_sum_mul_abs_sub_potential]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((le_potential_sub hconn hr hij).trans (le_abs_self _)) (total_rate_pos hconn hr).le)
  rw [← mul_div_assoc, mul_one]

/-- Lemma 5.6, line 1299. For rates of the form w(z) with w nondecreasing
and z bounded below by ℓ, we may take b equal to w(ℓ). -/
theorem abs_kappa_le_of_dist_eq_two (hij : G.dist i j = 2)
    (hb : 0 < b) (hl : ∀ v, b ≤ r v) (k h : V) :
    |κ i j k h| ≤ (2 / b) * (W / min (r i) (r j)) := by
  rw [abs_kappa_eq_sum_mul_abs_sub_potential]
  refine (mul_le_mul_of_nonneg_left ((abs_sub_potential_le hconn hr i j k h).trans
    (potential_sub_le_of_dist_eq_two hconn hr hij hb hl)) (total_rate_pos hconn hr).le).trans_eq ?_
  rw [div_mul_div_comm, ← mul_div_assoc, mul_comm W]

/-- Lemma 5.6, line 1300. We assume the bound on the sum over the union of
the two neighbour sets as in the paper. -/
theorem le_sum_abs_kappa_of_dist_eq_two (hij : G.dist i j = 2)
    (hγ : 0 < γ) (hs : ∑ s ∈ G.neighborFinset i ∪ G.neighborFinset j, r s ≤ γ) :
    γ⁻¹ * (W / r i) ≤ ∑ s ∈ G.neighborFinset i, |κ i j i s| := by
  have hne : i ≠ j := fun he ↦ by simp [he] at hij
  have hi : ∑ s ∈ G.neighborFinset i, r s ≤ γ :=
    (sum_le_sum_of_subset_of_nonneg subset_union_left (fun v _ _ ↦ (hr v).le)).trans hs
  simp only [abs_kappa_eq_sum_mul_abs_sub_potential, ← mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_sum_abs_sub_potential hconn hr hne hγ hi)
    (total_rate_pos hconn hr).le)
  rw [← one_div, div_mul_div_comm, one_mul, ← mul_div_assoc, mul_one]

end NonlinearVRJP.Poisson
