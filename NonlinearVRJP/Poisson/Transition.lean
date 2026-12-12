/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Transition probabilities of a finite continuous-time Markov chain

For Proposition 4.2 of `paper/main.tex`, lines 665–692, we consider a generator
H on a finite set V. By adding a scalar multiple of the identity, we obtain
an entrywise nonnegative matrix. We prove strict positivity of the transition
probabilities at time one by following a path of positive rates in the
exponential series. We also verify conservation of mass and stationarity.
-/

public section

open Matrix NormedSpace
open scoped Matrix.Norms.Operator

namespace NonlinearVRJP.Poisson

variable {V : Type*} [Fintype V] [DecidableEq V] {H A : Matrix V V ℝ}

/-- Any matrix A with AH = 0 is invariant under right multiplication by
the exponential of tH. -/
theorem mul_transition_of_mul_eq_zero (h : A * H = 0) (t : ℝ) :
    A * exp (t • H) = A := by
  have he : SemiconjBy A H 0 := by rw [SemiconjBy, h, zero_mul]
  simpa only [smul_zero, exp_zero, one_mul] using! (he.smul_right t).exp_right.eq

/-- Any matrix A with HA = 0 is invariant under left multiplication by
the exponential of tH. -/
theorem transition_mul_of_mul_eq_zero (h : H * A = 0) (t : ℝ) :
    exp (t • H) * A = A := by
  have he : SemiconjBy A 0 H := by rw [SemiconjBy, h, mul_zero]
  simpa only [smul_zero, exp_zero, mul_one] using! (he.smul_right t).exp_right.eq.symm

/-- Each row of the transition matrix sums to one. -/
theorem transition_row_sum (hs : ∀ i, ∑ j, H i j = 0) (t : ℝ) (i : V) :
    ∑ j, exp (t • H) i j = 1 := by
  let E : Matrix V V ℝ := Matrix.of fun _ _ ↦ 1
  have he : H * E = 0 := by
    ext i j
    simp [Matrix.mul_apply, E, hs]
  have h := congrArg (fun B : Matrix V V ℝ ↦ B i i) (transition_mul_of_mul_eq_zero he t)
  simpa only [Matrix.mul_apply, E, Matrix.of_apply, mul_one] using h

/-- A stationary row vector for H is stationary at each time t. -/
theorem transition_stationary {π : V → ℝ} (hπH : ∀ j, ∑ i, π i * H i j = 0)
    (t : ℝ) (j : V) : ∑ i, π i * exp (t • H) i j = π j := by
  let E : Matrix V V ℝ := Matrix.of fun _ j ↦ π j
  have he : E * H = 0 := by
    ext i j
    simp [Matrix.mul_apply, E, hπH]
  have h := congrArg (fun B : Matrix V V ℝ ↦ B j j) (mul_transition_of_mul_eq_zero he t)
  simpa only [Matrix.mul_apply, E, Matrix.of_apply] using h

private theorem exp_shift_identity (H : Matrix V V ℝ) (c : ℝ) :
    exp (c • (1 : Matrix V V ℝ) + H) = Real.exp c • exp H := by
  erw [NormedSpace.exp_add_of_commute ((Commute.one_left H).smul_left c),
    ← Algebra.algebraMap_eq_smul_one, ← algebraMap_exp_comm,
    Real.exp_eq_exp_ℝ, Algebra.smul_def]
  rfl

private theorem exists_nonnegative_shift (hpos : ∀ i j, i ≠ j → 0 ≤ H i j) :
    ∃ c : ℝ, ∀ i j, 0 ≤ (c • (1 : Matrix V V ℝ) + H) i j ∧
      H i j ≤ (c • (1 : Matrix V V ℝ) + H) i j := by
  let c := ∑ i, |H i i|
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨c, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst j
    have h : |H i i| ≤ c :=
      Finset.single_le_sum (f := fun k ↦ |H k k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    constructor <;> linarith only [hc, (neg_le_abs _).trans h]
  · simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, zero_add, le_refl, and_true]
      using hpos i j hij

private theorem pow_entry_nonneg (ha : ∀ i j, 0 ≤ A i j) (n : ℕ) (i j : V) :
    0 ≤ (A ^ n) i j := by
  induction n generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split <;> simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih k) (ha k j)

private theorem exists_pow_entry_pos (ha : ∀ i j, 0 ≤ A i j)
    (hle : ∀ i j, H i j ≤ A i j) {i j : V}
    (hp : Relation.ReflTransGen (fun i j ↦ 0 < H i j) i j) :
    ∃ n : ℕ, 0 < (A ^ n) i j := by
  induction hp with
  | refl => exact ⟨0, by simp⟩
  | @tail k j _ hkj ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_pos' (fun l _ ↦ mul_nonneg (pow_entry_nonneg ha n i l) (ha l j))
      ⟨k, Finset.mem_univ k, mul_pos hn (lt_of_lt_of_le hkj (hle k j))⟩

private theorem exp_entry_series (A : Matrix V V ℝ) (i j : V) :
    HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * (A ^ n) i j) (exp A i j) := by
  let L := Matrix.entryLinearMap ℝ ℝ i j
  have h := (exp_series_hasSum_exp' (𝕂 := ℝ) A).map L L.continuous_of_finiteDimensional
  simpa only [L, entryLinearMap_apply, Matrix.smul_apply, smul_eq_mul] using! h

/-- At nonnegative times each entry of the matrix exponential is nonnegative. -/
theorem transition_nonneg (hpos : ∀ i j, i ≠ j → 0 ≤ H i j)
    {t : ℝ} (ht : 0 ≤ t) (i j : V) : 0 ≤ exp (t • H) i j := by
  have hp : ∀ i j, i ≠ j → 0 ≤ (t • H) i j := fun i j hij ↦ mul_nonneg ht (hpos i j hij)
  obtain ⟨c, hc⟩ := exists_nonnegative_shift hp
  let A := c • (1 : Matrix V V ℝ) + t • H
  have h : 0 ≤ exp A i j := by
    refine (exp_entry_series A i j).nonneg fun n ↦ ?_
    exact mul_nonneg (by positivity) (pow_entry_nonneg (A := A) (fun k l ↦ (hc k l).1) n i j)
  rw [show A = c • (1 : Matrix V V ℝ) + t • H from rfl,
    exp_shift_identity, Matrix.smul_apply, smul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h (Real.exp_pos _)

/-- For an irreducible chain we have a positive transition probability
from i to j at time one. -/
theorem transition_pos (hpos : ∀ i j, i ≠ j → 0 ≤ H i j)
    (hirr : ∀ i j, Relation.ReflTransGen (fun i j ↦ 0 < H i j) i j)
    (i j : V) : 0 < exp H i j := by
  obtain ⟨c, hc⟩ := exists_nonnegative_shift hpos
  let A := c • (1 : Matrix V V ℝ) + H
  have ha : ∀ k l, 0 ≤ A k l := fun k l ↦ (hc k l).1
  obtain ⟨n, hn⟩ := exists_pow_entry_pos ha (fun k l ↦ (hc k l).2) (hirr i j)
  have h : 0 < exp A i j := by
    have hs := exp_entry_series A i j
    rw [← hs.tsum_eq]
    refine (mul_pos ?_ hn).trans_le (hs.summable.le_tsum n ?_)
    · positivity
    · exact fun m _ ↦ mul_nonneg (by positivity) (pow_entry_nonneg ha m i j)
  rw [show A = c • (1 : Matrix V V ℝ) + H from rfl,
    exp_shift_identity, Matrix.smul_apply, smul_eq_mul] at h
  exact pos_of_mul_pos_right h (Real.exp_pos _).le

end NonlinearVRJP.Poisson
