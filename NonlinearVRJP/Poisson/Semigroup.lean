/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.SemigroupDecay
public import NonlinearVRJP.Poisson.Transition
import Mathlib.Topology.UniformSpace.Matrix

/-!
# The integral of the transition matrices in Proposition 4.2

For a finite irreducible chain with generator `H` and invariant probability `π`,
let `P` be the matrix with each row equal to `π`. We prove the integrability
and Poisson identities in `paper/main.tex`, lines 664–680. We start from strict
positivity of the transition probabilities at time one.
-/

public section

open MeasureTheory NormedSpace Set
open scoped NNReal Matrix.Norms.Operator

namespace NonlinearVRJP.Poisson

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  {H : Matrix V V ℝ} {π : V → ℝ}

namespace SemigroupNorm

/-- We take the extended norm associated with the maximum absolute row sum.
The underlying topology is the product topology on the entries. -/
noncomputable scoped instance operatorContinuousENorm {n : Type*} [Fintype n] :
    ContinuousENorm (Matrix n n ℝ) :=
  @ESeminormedAddMonoid.toContinuousENorm _ _
    (@SeminormedAddGroup.toESeminormedAddMonoid (Matrix n n ℝ) inferInstance)

end SemigroupNorm

open scoped SemigroupNorm

omit [Nonempty V] in
private theorem norm_le_of_nonneg_row_sum {A : Matrix V V ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hA : ∀ i j, 0 ≤ A i j) (hs : ∀ i, ∑ j, A i j = x) : ‖A‖ ≤ x := by
  rw [Matrix.linfty_opNorm_def]
  apply (NNReal.coe_le_coe (r₂ := (⟨x, hx⟩ : ℝ≥0))).mpr
  apply Finset.sup_le
  intro i _
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_sum]
  simp only [coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg (hA i _)]
  exact (hs i).le

/-- Since all transition probabilities at time one are strictly positive, we
can subtract a positive multiple of `P` and retain nonnegative entries.
Each new row then has sum strictly less than one. -/
theorem exists_transition_contraction (hpos : ∀ i j, i ≠ j → 0 ≤ H i j)
    (hs : ∀ i, ∑ j, H i j = 0)
    (hirr : ∀ i j, Relation.ReflTransGen (fun i j ↦ 0 < H i j) i j)
    (hp : ∀ i, 0 ≤ π i) (ht : ∑ i, π i = 1) :
    let P : Matrix V V ℝ := Matrix.of fun _ j ↦ π j
    ∃ m > (0 : ℝ), ‖exp H - m • P‖ ≤ 1 - m := by
  intro P
  obtain ⟨q, hq⟩ := Finite.exists_min (fun p : V × V ↦ exp H p.1 p.2)
  let m := min (exp H q.1 q.2) 1
  have hm : 0 < m := lt_min (transition_pos hpos hirr _ _) zero_lt_one
  refine ⟨m, hm, norm_le_of_nonneg_row_sum (sub_nonneg.mpr (min_le_right _ _)) ?_ ?_⟩
  · intro i j
    change 0 ≤ exp H i j - m * π j
    have hπ : π j ≤ 1 := (Finset.single_le_sum (fun i _ ↦ hp i) (Finset.mem_univ j)).trans_eq ht
    exact sub_nonneg.mpr ((mul_le_of_le_one_right hm.le hπ).trans
      ((min_le_left _ _).trans (hq (i, j))))
  · intro i
    have he : ∑ j, exp H i j = 1 := by
      simpa only [one_smul] using transition_row_sum hs 1 i
    simp only [P, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, he, ht, mul_one]

omit [DecidableEq V] [Nonempty V] in
private theorem projection_identities (hs : ∀ i, ∑ j, H i j = 0)
    (ht : ∑ i, π i = 1) (hπH : ∀ j, ∑ i, π i * H i j = 0) :
    let P : Matrix V V ℝ := Matrix.of fun _ j ↦ π j
    H * P = 0 ∧ P * H = 0 ∧ P * P = P := by
  intro P
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, P, Matrix.of_apply, ← Finset.sum_mul, hs, zero_mul,
      Matrix.zero_apply]
  · ext i j
    simp only [Matrix.mul_apply, P, Matrix.of_apply, hπH, Matrix.zero_apply]
  · ext i j
    simp only [Matrix.mul_apply, P, Matrix.of_apply, ← Finset.sum_mul, ht, one_mul]

/-- We prove exponential convergence of the transition matrices to the invariant
projection in the maximum absolute row sum norm. -/
theorem exists_semigroup_exp_bound (hpos : ∀ i j, i ≠ j → 0 ≤ H i j)
    (hs : ∀ i, ∑ j, H i j = 0)
    (hirr : ∀ i j, Relation.ReflTransGen (fun i j ↦ 0 < H i j) i j)
    (hp : ∀ i, 0 ≤ π i) (ht : ∑ i, π i = 1) (hπH : ∀ j, ∑ i, π i * H i j = 0) :
    let P : Matrix V V ℝ := Matrix.of fun _ j ↦ π j
    ∃ m > (0 : ℝ), ∃ C > (0 : ℝ), ∀ t ≥ (0 : ℝ),
      ‖P - exp (t • H)‖ ≤ C * Real.exp (-m * t) := by
  obtain ⟨m, hm, hc⟩ := exists_transition_contraction hpos hs hirr hp ht
  obtain ⟨hHP, hPH, hPP⟩ := projection_identities hs ht hπH
  exact ⟨m, hm, exists_exp_bound_of_transition_contraction hPP
    (mul_transition_of_mul_eq_zero hPH) (transition_mul_of_mul_eq_zero hHP) hm hc⟩

/-- **Proposition 4.2**. For the semigroup integral of lines 664–680, we prove
absolute integrability, the Poisson equations and the two projection identities. -/
theorem semigroup_poisson_identities (hpos : ∀ i j, i ≠ j → 0 ≤ H i j)
    (hs : ∀ i, ∑ j, H i j = 0)
    (hirr : ∀ i j, Relation.ReflTransGen (fun i j ↦ 0 < H i j) i j)
    (hp : ∀ i, 0 ≤ π i) (ht : ∑ i, π i = 1) (hπH : ∀ j, ∑ i, π i * H i j = 0) :
    let P : Matrix V V ℝ := Matrix.of fun _ j ↦ π j
    let Q := ∫ t in Ioi (0 : ℝ), P - exp (t • H)
    IntegrableOn (fun t : ℝ ↦ P - exp (t • H)) (Ioi 0) ∧
      H * Q = 1 - P ∧ P * Q = 0 ∧ Q * H = 1 - P ∧ Q * P = 0 := by
  obtain ⟨m, hm, hc⟩ := exists_transition_contraction hpos hs hirr hp ht
  obtain ⟨hHP, hPH, hPP⟩ := projection_identities hs ht hπH
  exact poisson_identities_of_transition_contraction hHP hPH hPP
    (mul_transition_of_mul_eq_zero hPH) (transition_mul_of_mul_eq_zero hHP) hm hc

/-- The rows of the semigroup integral have sum zero. -/
theorem semigroup_poisson_row_sum (hpos : ∀ i j, i ≠ j → 0 ≤ H i j)
    (hs : ∀ i, ∑ j, H i j = 0)
    (hirr : ∀ i j, Relation.ReflTransGen (fun i j ↦ 0 < H i j) i j)
    (hp : ∀ i, 0 ≤ π i) (ht : ∑ i, π i = 1) (hπH : ∀ j, ∑ i, π i * H i j = 0)
    (i : V) :
    let P : Matrix V V ℝ := Matrix.of fun _ j ↦ π j
    let Q := ∫ t in Ioi (0 : ℝ), P - exp (t • H)
    ∑ j, Q i j = 0 := by
  intro P Q
  let U : Matrix V V ℝ := Matrix.of fun _ _ ↦ 1
  have hPU : P * U = U := by
    ext j k
    simp [P, U, Matrix.mul_apply, ht]
  have hQP : Q * P = 0 := (semigroup_poisson_identities hpos hs hirr hp ht hπH).2.2.2.2
  have hQU : Q * U = 0 := by rw [← hPU, ← Matrix.mul_assoc, hQP, Matrix.zero_mul]
  simpa only [U, Matrix.mul_apply, Matrix.of_apply, mul_one, Matrix.zero_apply] using
    congrArg (fun A : Matrix V V ℝ ↦ A i i) hQU

end NonlinearVRJP.Poisson
