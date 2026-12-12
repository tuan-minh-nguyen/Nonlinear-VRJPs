/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.Basic

/-!
# The two Poisson equations and the row sums of Q

For the generator of the reinforced process on a finite connected graph,
we prove the identities in paper/main.tex, lines 676–679 and 860, with Q
defined by the explicit formula of Proposition 4.2. We first apply the
column identities to a function f. We then compare Q(Hf) with f using the
maximum principle and the invariant mean.
-/

public section

open Finset

namespace NonlinearVRJP.Poisson

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (hconn : G.Connected) {r : V → ℝ} (hr : ∀ v, 0 < r v)

local notation "Q" => poissonQ hconn hr

omit [DecidableEq V] in
private lemma gen_sub (r f g : V → ℝ) (i : V) :
    gen G r (fun k ↦ f k - g k) i = gen G r f i - gen G r g i := by
  simp only [gen, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ ↦ by ring

include hconn hr in
omit [DecidableEq V] in
/-- A harmonic function is constant and equals its mean in the invariant law. -/
theorem eq_invariant_mean_of_gen_eq_zero (f : V → ℝ) (hf : ∀ k, gen G r f k = 0) (i : V) :
    f i = ∑ k, invariant r k * f k := by
  have := hconn.nonempty
  have hzero : (fun k ↦ f k - f i) = 0 := by
    refine eq_zero_of_gen_eq_zero hconn hr (j := i) (sub_self _) fun k _ ↦ ?_
    rw [gen_sub r f (fun _ ↦ f i), hf, gen_const, sub_zero]
  have he (k : V) : f k = f i := sub_eq_zero.mp (congrFun hzero k)
  calc
    _ = ∑ k, invariant r k * f i := by rw [← sum_mul, sum_invariant r hr, one_mul]
    _ = _ := sum_congr rfl fun k _ ↦ by rw [he k]

/-- We apply the identity HQ = I − Π to an arbitrary function f. -/
theorem gen_poissonQ_mul (f : V → ℝ) (i : V) :
    gen G r (fun k ↦ ∑ j, Q k j * f j) i = f i - ∑ j, invariant r j * f j := by
  calc
    _ = ∑ j, gen G r (fun k ↦ Q k j) i * f j := by
      simp only [gen, ← sum_sub_distrib, mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring
    _ = _ := by simp [gen_poissonQ, sub_mul, sum_sub_distrib, ite_mul]

/-- The invariant mean of Qf vanishes for every f. -/
theorem sum_invariant_mul_poissonQ_mul (f : V → ℝ) :
    ∑ i, invariant r i * (∑ j, Q i j * f j) = 0 := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, sum_invariant_mul_poissonQ, zero_mul, sum_const_zero]

/-- We apply the identity QH = I − Π to an arbitrary function f. -/
theorem poissonQ_mul_gen (f : V → ℝ) (i : V) :
    ∑ j, Q i j * gen G r f j = f i - ∑ j, invariant r j * f j := by
  let g := fun k ↦ ∑ j, Q k j * gen G r f j
  have hd (k : V) : gen G r (fun u ↦ g u - f u) k = 0 := by
    rw [gen_sub, show gen G r g k = _ from gen_poissonQ_mul hconn hr (gen G r f) k,
      sum_invariant_mul_gen, sub_zero, sub_self]
  have he := eq_invariant_mean_of_gen_eq_zero hconn hr _ hd i
  have hmean : ∑ k, invariant r k * g k = 0 :=
    sum_invariant_mul_poissonQ_mul hconn hr (gen G r f)
  simp only [mul_sub, sum_sub_distrib, hmean, zero_sub] at he
  change g i = _
  exact (sub_eq_iff_eq_add.mp he).trans (by rw [add_comm, sub_eq_add_neg])

/-- The equation QH = I − Π, evaluated at row i and column j. -/
theorem poissonQ_gen (i j : V) :
    ∑ k, Q i k * gen G r (fun v ↦ if v = j then 1 else 0) k =
      (if i = j then 1 else 0) - invariant r j := by
  simpa [mul_ite] using poissonQ_mul_gen hconn hr (fun v ↦ if v = j then 1 else 0) i

/-- Every row of Q has sum zero (paper/main.tex, line 679). -/
theorem sum_poissonQ (i : V) : ∑ j, Q i j = 0 := by
  have := hconn.nonempty
  have hh (k : V) : gen G r (fun u ↦ ∑ j, Q u j) k = 0 := by
    simpa only [mul_one, sum_invariant r hr, sub_self] using
      gen_poissonQ_mul hconn hr (fun _ ↦ 1) k
  rw [eq_invariant_mean_of_gen_eq_zero hconn hr _ hh i]
  simpa only [mul_one] using sum_invariant_mul_poissonQ_mul hconn hr (fun _ ↦ 1)

end NonlinearVRJP.Poisson
