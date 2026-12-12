/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.Phi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-!
# Pointwise bounds on the carré du champ of φ

We consider the integrand Λ in Proposition 5.1(a) (`paper/main.tex`, lines
882–888). For adjacent vertices, we prove the estimates in the proof of
Proposition 5.5 (lines 1108–1115). Using the upper bound on κ with constant
one, we obtain the upper bound on Λ with constant one as well.
For Proposition 5.7 (lines 1444–1459), we apply the weighted Cauchy–Schwarz
inequality to the generator at the first endpoint.
-/

@[expose] public section

noncomputable section

open Finset

namespace NonlinearVRJP.Poisson

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (hconn : G.Connected) {r : V → ℝ} (hr : ∀ v, 0 < r v) {i j : V} {ε : ℝ}

local notation "W" => ∑ v, r v
local notation "κ" => kappa hconn hr
local notation "φ" => phi hconn hr

/-- The rate Λ at the current vertex `k` for the ordered pair `i, j`. -/
def bracketRate (i j k : V) : ℝ :=
  ∑ h ∈ G.neighborFinset k, r h / W ^ 2 * (κ i j k h) ^ 2

local notation "Λ" => bracketRate hconn hr

theorem bracketRate_eq_gen (i j k : V) :
    Λ i j k = gen G r (φ i j ^ 2) k - 2 * φ i j k * gen G r (φ i j) k :=
  (gen_phi_sq_sub_two_mul_gen_phi hconn hr i j k).symm

theorem bracketRate_nonneg (i j k : V) : 0 ≤ Λ i j k :=
  sum_nonneg fun h _ ↦ mul_nonneg (div_nonneg (hr h).le (sq_nonneg _)) (sq_nonneg _)

/-- We estimate each jump from `k` using Lemma 5.4. -/
theorem bracketRate_le_of_adj (hij : G.Adj i j) (k : V) :
    Λ i j k ≤ (∑ h ∈ G.neighborFinset k, r h) / (r i * r j) ^ 2 := by
  have hW : 0 < W := sum_pos (fun v _ ↦ hr v) ⟨k, mem_univ _⟩
  rw [bracketRate, sum_div]
  refine sum_le_sum fun h _ ↦ ?_
  calc
    _ ≤ r h / W ^ 2 * (W / (r i * r j)) ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hr h).le (sq_nonneg _))
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_kappa_le_of_adj hconn hr hij k h) _
    _ = _ := by rw [div_pow, div_mul_div_comm, mul_comm (r h), mul_div_mul_left _ _ (pow_ne_zero 2 hW.ne')]

/-- At `i` we keep only the jump from `i` to `j` in the sum. -/
theorem le_bracketRate_of_adj (hij : G.Adj i j) :
    1 / (r j * (∑ s ∈ G.neighborFinset j, r s) ^ 2) ≤ Λ i j i := by
  have hW : 0 < W := sum_pos (fun v _ ↦ hr v) ⟨i, mem_univ _⟩
  have hj := hr j
  have hs : 0 < ∑ s ∈ G.neighborFinset j, r s :=
    sum_pos (fun v _ ↦ hr v) ⟨i, (G.mem_neighborFinset _ _).mpr hij.symm⟩
  calc
    _ = r j / W ^ 2 * (W / (r j * ∑ s ∈ G.neighborFinset j, r s)) ^ 2 := by
      field_simp
    _ ≤ r j / W ^ 2 * (κ i j i j) ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hj.le (sq_nonneg _))
      rw [← sq_abs (κ i j i j)]
      exact pow_le_pow_left₀ (div_nonneg hW.le (mul_pos hj hs).le) (le_abs_kappa hconn hr hij.ne) _
    _ ≤ _ := single_le_sum (f := fun h ↦ r h / W ^ 2 * (κ i j i h) ^ 2)
      (fun h _ ↦ mul_nonneg (div_nonneg (hr h).le (sq_nonneg _)) (sq_nonneg _))
      ((G.mem_neighborFinset _ _).mpr hij)

/-- If each endpoint accounts for at least a fraction ε of the total rate,
we obtain an estimate uniform in the current vertex. -/
theorem bracketRate_le_of_adj_of_mul_le (hij : G.Adj i j) (hε : 0 < ε)
    (hi : ε * W ≤ r i) (hj : ε * W ≤ r j) (k : V) :
    Λ i j k ≤ 1 / (ε ^ 4 * W ^ 3) := by
  have hW : 0 < W := sum_pos (fun v _ ↦ hr v) ⟨k, mem_univ _⟩
  have hs : ∑ h ∈ G.neighborFinset k, r h ≤ W :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun h _ _ ↦ (hr h).le
  have hp := mul_pos hε hW
  have hm : ε * W * (ε * W) ≤ r i * r j := mul_le_mul hi hj hp.le (hr i).le
  refine (bracketRate_le_of_adj hconn hr hij k).trans ?_
  calc
    _ ≤ W / (ε * W * (ε * W)) ^ 2 := div_le_div₀ hW.le hs (pow_pos (mul_pos hp hp) _)
      (pow_le_pow_left₀ (mul_pos hp hp).le hm _)
    _ = _ := by field_simp

/-- For the lower bound at `i` we only need the fraction at `i`. -/
theorem le_bracketRate_of_adj_of_mul_le (hij : G.Adj i j) (hε : 0 < ε)
    (hi : ε * W ≤ r i) : ε ^ 3 / r i ^ 3 ≤ Λ i j i := by
  have hW : 0 < W := sum_pos (fun v _ ↦ hr v) ⟨i, mem_univ _⟩
  have hj : r j ≤ W := single_le_sum (f := r) (fun h _ ↦ (hr h).le) (mem_univ _)
  have hs : 0 < ∑ s ∈ G.neighborFinset j, r s :=
    sum_pos (fun v _ ↦ hr v) ⟨i, (G.mem_neighborFinset _ _).mpr hij.symm⟩
  have hs' : ∑ s ∈ G.neighborFinset j, r s ≤ W :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun h _ _ ↦ (hr h).le
  calc
    _ ≤ 1 / W ^ 3 := by
      rw [div_le_div_iff₀ (pow_pos (hr i) _) (pow_pos hW _), one_mul, ← mul_pow]
      exact pow_le_pow_left₀ (mul_pos hε hW).le hi _
    _ ≤ 1 / (r j * (∑ s ∈ G.neighborFinset j, r s) ^ 2) := by
      apply one_div_le_one_div_of_le (mul_pos (hr j) (pow_pos hs _))
      rw [show W ^ 3 = W * W ^ 2 by ring]
      exact mul_le_mul hj (pow_le_pow_left₀ hs.le hs' _) (sq_nonneg _) hW.le
    _ ≤ _ := le_bracketRate_of_adj hconn hr hij

variable {K b γ : ℝ}

/-- The estimate in line 1458 for any common bound on the absolute values of κ
over the neighbours of the current vertex. -/
theorem bracketRate_le_of_abs_kappa_le (i j k : V)
    (hk : ∀ h ∈ G.neighborFinset k, |κ i j k h| ≤ K) :
    Λ i j k ≤ K ^ 2 / W ^ 2 * ∑ h ∈ G.neighborFinset k, r h := by
  rw [bracketRate, mul_sum]
  refine sum_le_sum fun h hh ↦ ?_
  calc
    _ ≤ r h / W ^ 2 * K ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hr h).le (sq_nonneg _))
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hk h hh) _
    _ = _ := by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm (r h)]

/-- For vertices at distance two, `b` is a positive lower bound on all rates
and ε is a positive lower bound on the fraction at either endpoint. -/
theorem bracketRate_le_of_dist_eq_two (hij : G.dist i j = 2)
    (hb : 0 < b) (hl : ∀ v, b ≤ r v) (hε : 0 < ε)
    (hi : ε * W ≤ r i) (hj : ε * W ≤ r j) (k : V) :
    Λ i j k ≤ (2 / (b * ε)) ^ 2 / W ^ 2 * ∑ h ∈ G.neighborFinset k, r h := by
  have hm : W / min (r i) (r j) ≤ 1 / ε := by
    rw [div_le_div_iff₀ (lt_min (hr i) (hr j)) hε, one_mul, mul_comm]
    exact le_min hi hj
  refine bracketRate_le_of_abs_kappa_le hconn hr i j k fun h _ ↦ ?_
  refine (abs_kappa_le_of_dist_eq_two hconn hr hij hb hl k h).trans ?_
  refine (mul_le_mul_of_nonneg_left hm (div_nonneg (by norm_num) hb.le)).trans_eq ?_
  rw [div_mul_div_comm, mul_one]

/-- We apply the weighted Cauchy–Schwarz inequality to the generator of φ at `i`.
For the lower bound in line 1447 we need only distinct endpoints and an upper
bound γ on the sum of the rates over the neighbours of `i`. -/
theorem le_bracketRate_of_ne (hij : i ≠ j) (hγ : 0 < γ)
    (hs : ∑ h ∈ G.neighborFinset i, r h ≤ γ) :
    1 / (γ * r i ^ 2) ≤ Λ i j i := by
  have hgen : gen G r (φ i j) i = 1 / r i := by
    rw [gen_phi, ite_eq_left rfl, ite_eq_right hij, zero_div, sub_zero]
  have hcs : (gen G r (φ i j) i) ^ 2 ≤ (∑ h ∈ G.neighborFinset i, r h) * Λ i j i := by
    rw [bracketRate_eq_gen, gen_sq_sub_two_mul_gen, gen]
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun h _ ↦ (hr h).le)
      (fun h _ ↦ mul_nonneg (hr h).le (sq_nonneg _)) (fun h _ ↦ by ring_nf; exact le_rfl)
  calc
    _ = (1 / r i) ^ 2 / γ := by rw [div_pow, one_pow, div_div, mul_comm]
    _ ≤ _ := by
      rw [div_le_iff₀' hγ, ← hgen]
      exact hcs.trans (mul_le_mul_of_nonneg_right hs (bracketRate_nonneg hconn hr i j i))

/-- The lower bound under the assumptions of Lemma 5.6. -/
theorem le_bracketRate_of_dist_eq_two (hij : G.dist i j = 2) (hγ : 0 < γ)
    (hs : ∑ h ∈ G.neighborFinset i ∪ G.neighborFinset j, r h ≤ γ) :
    1 / (γ * r i ^ 2) ≤ Λ i j i := by
  have hne : i ≠ j := fun he ↦ by simp [he] at hij
  exact le_bracketRate_of_ne hconn hr hne hγ
    ((sum_le_sum_of_subset_of_nonneg subset_union_left (fun h _ _ ↦ (hr h).le)).trans hs)

end NonlinearVRJP.Poisson
