/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Lemma B.2: matrix determinant lemma and Sherman–Morrison formula

Source: `paper/main.tex`, Lemma B.2 (`SM.formula`), lines 2380–2388
(cited there from Hager, *Updating the inverse of a matrix*).

For a non-singular `A ∈ ℝ^{n×n}` and column vectors `u, v ∈ ℝ^n`,
`det(A + u vᵀ) = (1 + vᵀ A⁻¹ u) det A`, and if `1 + vᵀ A⁻¹ u ≠ 0` then
`(A + u vᵀ)⁻¹ = A⁻¹ − A⁻¹ u vᵀ A⁻¹ / (1 + vᵀ A⁻¹ u)`.

Here `u vᵀ` is `Matrix.vecMulVec u v` and `vᵀ A⁻¹ u` is `v ⬝ᵥ (A⁻¹ *ᵥ u)`.
-/

public section

open Matrix

namespace NonlinearVRJP

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Lemma B.2**, determinant part (matrix determinant lemma, paper line 2382). -/
theorem det_add_vecMulVec {A : Matrix n n ℝ} (hA : IsUnit A.det) (u v : n → ℝ) :
    (A + vecMulVec u v).det = (1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) * A.det := by
  rw [vecMulVec_eq (ι := Unit), det_add_replicateCol_mul_replicateRow hA, mul_comm]
  congr 1
  rw [det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, replicateRow_apply,
    replicateCol_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  ring

/-- **Lemma B.2**, inverse part (Sherman–Morrison formula, paper lines 2384–2386). -/
theorem inv_add_vecMulVec {A : Matrix n n ℝ} (hA : IsUnit A.det) (u v : n → ℝ)
    (h : 1 + v ⬝ᵥ (A⁻¹ *ᵥ u) ≠ 0) :
    (A + vecMulVec u v)⁻¹ =
      A⁻¹ - (1 + v ⬝ᵥ (A⁻¹ *ᵥ u))⁻¹ • (A⁻¹ * vecMulVec u v * A⁻¹) := by
  set s := v ⬝ᵥ (A⁻¹ *ᵥ u) with hs
  apply inv_eq_right_inv
  set U := vecMulVec u v with hU
  have hAA : A * A⁻¹ = 1 := mul_nonsing_inv A hA
  -- `u vᵀ A⁻¹ u vᵀ = s • u vᵀ`
  have hkey : U * A⁻¹ * U = s • U := by
    ext i j
    simp only [hU, Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, hs,
      dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hAX : A * (A⁻¹ * U * A⁻¹) = U * A⁻¹ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hAA, Matrix.one_mul]
  have hUX : U * (A⁻¹ * U * A⁻¹) = s • (U * A⁻¹) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hkey, smul_mul_assoc]
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, hAA,
    hAX, hUX, smul_smul]
  have hcs : (1 + s)⁻¹ * s = 1 - (1 + s)⁻¹ := by
    field_simp
    ring
  rw [hcs]
  module

end NonlinearVRJP
