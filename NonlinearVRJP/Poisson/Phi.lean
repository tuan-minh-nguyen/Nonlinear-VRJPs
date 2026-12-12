/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.PotentialBounds
import Mathlib.Algebra.BigOperators.Field

/-!
# The function φ and its generator

We prove the finite graph identities in Propositions 5.1 and 5.2
(paper/main.tex, lines 864–865, 905–928 and 949–955). For an array r of
positive rates, we write W for its sum. We compute the jump of φ from k
to h, its carré du champ and the action of the generator on φ. We also
express φ in terms of κ by averaging its increments in the invariant law.
-/

@[expose] public section

noncomputable section

open Finset

namespace NonlinearVRJP.Poisson

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (hconn : G.Connected) {r : V → ℝ} (hr : ∀ v, 0 < r v)

local notation "W" => ∑ v, r v
local notation "Q" => poissonQ hconn hr
local notation "κ" => kappa hconn hr

/-- The function φ of paper/main.tex, lines 864–865, with rates r. -/
def phi (i j k : V) : ℝ :=
  Q k i / r i - Q k j / r j

local notation "φ" => phi hconn hr

private lemma poissonQ_div_rate (k i : V) :
    Q k i / r i = ((∑ h, invariant r h * hit hconn hr i h) - hit hconn hr i k) / W := by
  rw [poissonQ, invariant, div_mul_eq_mul_div, div_right_comm, mul_div_cancel_left₀ _ (hr i).ne']

/-- For a jump from k to h, the increment of φ is κ divided by the total rate. -/
theorem phi_sub_phi (i j k h : V) :
    φ i j h - φ i j k = κ i j k h / W := by
  simp only [phi, poissonQ_div_rate, kappa]
  ring

omit [DecidableEq V] in
/-- The carré du champ for a real function on the vertices. -/
theorem gen_sq_sub_two_mul_gen (r f : V → ℝ) (k : V) :
    gen G r (f ^ 2) k - 2 * f k * gen G r f k =
      ∑ h ∈ G.neighborFinset k, r h * (f h - f k) ^ 2 := by
  rw [gen, gen, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun h _ ↦ ?_
  simp only [Pi.pow_apply]
  ring

/-- The integrand of the predictable quadratic variation in Proposition 5.1(a). -/
theorem gen_phi_sq_sub_two_mul_gen_phi (i j k : V) :
    gen G r (φ i j ^ 2) k - 2 * φ i j k * gen G r (φ i j) k =
      ∑ h ∈ G.neighborFinset k, r h / W ^ 2 * (κ i j k h) ^ 2 := by
  rw [gen_sq_sub_two_mul_gen]
  refine sum_congr rfl fun h _ ↦ ?_
  rw [phi_sub_phi, div_pow, ← mul_div_assoc, div_mul_eq_mul_div]

/-- The mean of φ in the invariant law is zero. -/
theorem sum_invariant_mul_phi (i j : V) : ∑ k, invariant r k * φ i j k = 0 := by
  simp only [phi, mul_sub, ← mul_div_assoc, sum_sub_distrib, ← sum_div,
    sum_invariant_mul_poissonQ, zero_div, sub_zero]

/-- We recover φ from the increments in Proposition 5.1(b), line 928. -/
theorem phi_eq_neg_sum_kappa (i j k : V) :
    φ i j k = -(∑ h ∈ univ.erase k, r h * κ i j k h) / W ^ 2 := by
  have := hconn.nonempty
  have hzero : κ i j k k = 0 := by simp [kappa]
  rw [sum_erase_eq_sub (mem_univ k), hzero, mul_zero, sub_zero]
  calc
    _ = (∑ h, invariant r h * φ i j k) - ∑ h, invariant r h * φ i j h := by
      rw [← sum_mul, sum_invariant r hr, one_mul, sum_invariant_mul_phi, sub_zero]
    _ = _ := by
      rw [← sum_sub_distrib, neg_div, sum_div, ← sum_neg_distrib]
      refine sum_congr rfl fun h _ ↦ ?_
      rw [← mul_sub, ← neg_sub, phi_sub_phi, invariant, mul_neg, div_mul_div_comm, sq]

/-- In the difference of the two Poisson equations, the terms from the
invariant law cancel. This is the integrand in Proposition 5.2, line 954. -/
theorem gen_phi (i j k : V) :
    gen G r (φ i j) k =
      (if k = i then 1 else 0) / r i - (if k = j then 1 else 0) / r j := by
  have he (l : V) : invariant r l / r l = 1 / W := by
    rw [invariant, div_right_comm, div_self (hr l).ne']
  calc
    _ = gen G r (fun h ↦ Q h i) k / r i - gen G r (fun h ↦ Q h j) k / r j := by
      rw [gen, gen, gen, sum_div, sum_div, ← sum_sub_distrib]
      exact sum_congr rfl fun h _ ↦ by unfold phi; ring
    _ = _ := by
      rw [gen_poissonQ, gen_poissonQ, sub_div, sub_div, he i, he j, sub_sub_sub_cancel_right]

end NonlinearVRJP.Poisson
