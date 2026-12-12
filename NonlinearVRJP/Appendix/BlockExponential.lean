/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Lemma B.1 on the exponential of a block upper triangular matrix

In Lemma B.1 (`paper/main.tex`, lines 2362–2378), we write `A`, `B` and `D` for the
upper left, upper right and lower right blocks, respectively. We compute the upper
right block by integration. When `A = 0` and `D` is invertible, we evaluate the integral.
-/

public section

open Matrix NormedSpace MeasureTheory
open scoped Matrix.Norms.Operator

namespace NonlinearVRJP

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private theorem continuous_exp_smul_matrix (A : Matrix m m ℝ) :
    Continuous (fun s : ℝ ↦ exp (s • A)) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_exp_smul_const A s).continuousAt

/-- We differentiate the product of the two exponentials with respect to the time `s`. -/
private theorem integral_exp_sub_matrix (A F : Matrix m m ℝ) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, exp ((t - s) • A) * (F - A) * exp (s • F)) =
      exp (t • F) - exp (t • A) := by
  have h : Continuous (fun s : ℝ ↦ exp ((t - s) • A) * (F - A) * exp (s • F)) :=
    (((continuous_exp_smul_matrix A).comp (continuous_const.sub continuous_id)).mul
      continuous_const).mul (continuous_exp_smul_matrix F)
  have hderiv (s : ℝ) :
      HasDerivAt (fun u ↦ exp ((t - u) • A) * exp (u • F))
        (exp ((t - s) • A) * (F - A) * exp (s • F)) s := by
    have hd := (hasDerivAt_exp_smul_const A (t - s)).scomp s ((hasDerivAt_id' s).const_sub t)
    simpa only [Function.comp_def, Pi.mul_def, neg_smul, one_smul, neg_mul, mul_neg, mul_add,
      add_mul, sub_eq_neg_add, mul_assoc] using! hd.mul (hasDerivAt_exp_smul_const' F s)
  simpa only [sub_self, sub_zero, zero_smul, exp_zero, one_mul, mul_one] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (h.intervalIntegrable (0 : ℝ) t)

private theorem exp_blocks_diag (A : Matrix m m ℝ) (D : Matrix n n ℝ) :
    exp (fromBlocks A 0 0 D) = fromBlocks (exp A) 0 0 (exp D) := by
  let L : (Matrix m m ℝ × Matrix n n ℝ) →ₗ[ℝ] Matrix (m ⊕ n) (m ⊕ n) ℝ :=
    { toFun := fun p ↦ fromBlocks p.1 0 0 p.2
      map_add' := by intros; simp [fromBlocks_add]
      map_smul' := by intros; simp [fromBlocks_smul] }
  have h := ((exp_series_hasSum_exp' (𝕂 := ℝ) A).prodMk (exp_series_hasSum_exp' (𝕂 := ℝ) D)).map
    L L.continuous_of_finiteDimensional
  apply (exp_series_hasSum_exp' (𝕂 := ℝ) (fromBlocks A 0 0 D)).unique
  simpa only [fromBlocks_diagonal_pow, fromBlocks_smul, smul_zero] using! h

private theorem exp_blocks_integrand (A : Matrix m m ℝ) (B : Matrix m n ℝ) (D : Matrix n n ℝ)
    (u s : ℝ) :
    exp (u • fromBlocks A 0 0 D) * (fromBlocks A B 0 D - fromBlocks A 0 0 D) *
        exp (s • fromBlocks A B 0 D) =
      fromBlocks 0 (exp (u • A) * B * exp (s • D)) 0 0 := by
  -- We project onto the second summand and compare the lower block rows.
  let W := fromBlocks (0 : Matrix m m ℝ) 0 0 (1 : Matrix n n ℝ)
  let N := fromBlocks (0 : Matrix m m ℝ) B 0 (0 : Matrix n n ℝ)
  have hWF : SemiconjBy W (fromBlocks A B 0 D) (fromBlocks A 0 0 D) := by
    simp [SemiconjBy, W, fromBlocks_multiply]
  have hWG : SemiconjBy W (fromBlocks A 0 0 D) (fromBlocks A 0 0 D) := by
    simp [SemiconjBy, W, fromBlocks_multiply]
  have hW := (hWF.smul_right s).exp_right.eq.trans (hWG.smul_right s).exp_right.eq.symm
  have hNW : N * W = N := by simp [N, W, fromBlocks_multiply]
  have hN : fromBlocks A B 0 D - fromBlocks A 0 0 D = N := by
    simp only [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, add_neg_cancel, neg_zero, add_zero, N]
  have hNW' : N * exp (s • fromBlocks A B 0 D) = N * exp (s • fromBlocks A 0 0 D) := by
    rw [← hNW, mul_assoc, mul_assoc]
    exact congrArg (N * ·) hW
  rw [hN, mul_assoc, hNW', ← mul_assoc]
  simp [N, fromBlocks_smul, exp_blocks_diag, fromBlocks_multiply]

/-- **Lemma B.1**. We express the upper right block of the matrix exponential as an integral. -/
theorem exp_fromBlocks_upper (A : Matrix m m ℝ) (B : Matrix m n ℝ) (D : Matrix n n ℝ) (t : ℝ) :
    exp (t • fromBlocks A B 0 D) =
      fromBlocks (exp (t • A))
        (∫ s in (0 : ℝ)..t, exp ((t - s) • A) * B * exp (s • D)) 0 (exp (t • D)) := by
  let L : Matrix m n ℝ →ₗ[ℝ] Matrix (m ⊕ n) (m ⊕ n) ℝ :=
    { toFun := fun X ↦ fromBlocks 0 X 0 0
      map_add' := by intros; simp [fromBlocks_add]
      map_smul' := by intros; simp [fromBlocks_smul] }
  have hc : Continuous (fun s : ℝ ↦ exp ((t - s) • A) * B * exp (s • D)) :=
    (((continuous_exp_smul_matrix A).comp (continuous_const.sub continuous_id)).matrix_mul
      continuous_const).matrix_mul (continuous_exp_smul_matrix D)
  have h := integral_exp_sub_matrix (fromBlocks A 0 0 D) (fromBlocks A B 0 D) t
  simp only [exp_blocks_integrand] at h
  have heq : exp (t • fromBlocks A B 0 D) - exp (t • fromBlocks A 0 0 D) =
      fromBlocks 0 (∫ s in (0 : ℝ)..t, exp ((t - s) • A) * B * exp (s • D)) 0 0 :=
    h.symm.trans (L.toContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
      (hc.intervalIntegrable (0 : ℝ) t))
  rw [eq_add_of_sub_eq heq]
  simp [fromBlocks_smul, exp_blocks_diag, fromBlocks_add]

/-- **Lemma B.1**, special case. When the upper left block vanishes and the lower
right block is invertible, we compute the upper right block explicitly. -/
theorem exp_fromBlocks_zero_upper (B : Matrix m n ℝ) (D : Matrix n n ℝ)
    (hD : IsUnit D.det) (t : ℝ) :
    exp (t • fromBlocks (0 : Matrix m m ℝ) B 0 D) =
      fromBlocks 1 (B * (exp (t • D) - 1) * D⁻¹) 0 (exp (t • D)) := by
  let L : Matrix n n ℝ →ₗ[ℝ] Matrix m n ℝ :=
    { toFun := fun X ↦ B * X * D⁻¹
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; simp [Matrix.mul_smul, Matrix.smul_mul] }
  have hc : Continuous (fun s : ℝ ↦ exp (s • D) * D) :=
    (continuous_exp_smul_matrix D).mul continuous_const
  have hi := hc.intervalIntegrable (μ := volume) (0 : ℝ) t
  have h : (∫ s in (0 : ℝ)..t, exp (s • D) * D) = exp (t • D) - 1 := by
    simpa only [zero_smul, exp_zero] using!
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hasDerivAt_exp_smul_const D s) hi
  have heq : (∫ s in (0 : ℝ)..t, B * (exp (s • D) * D) * D⁻¹) = B * (exp (t • D) - 1) * D⁻¹ :=
    (L.toContinuousLinearMap.intervalIntegral_comp_comm hi).trans
      (congrArg L.toContinuousLinearMap h)
  rw [exp_fromBlocks_upper]
  simp only [smul_zero, exp_zero, Matrix.one_mul]
  congr 1
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv D hD, Matrix.mul_one] using heq

end NonlinearVRJP
