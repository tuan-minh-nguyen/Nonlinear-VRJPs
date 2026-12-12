/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Appendix.MatrixTree
public import NonlinearVRJP.Poisson.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The reduced VRJP generator

For Proposition 5.3 of `paper/main.tex`, lines 974–994, we take the weight of an edge to be
the rate at its destination. We verify the action of the matrix on functions as in
lines 836–849. We identify the reduced determinant and all its cofactors on a finite
vertex type without choosing an ordering.
-/

@[expose] public section

noncomputable section

open Matrix Finset Function

namespace NonlinearVRJP

open DirectedForest

namespace Poisson

variable {V : Type*} [DecidableEq V] [Fintype V]

private theorem det_principal (M : Matrix V V ℝ) (j : V) :
    (M.submatrix (Subtype.val : {v // v ≠ j} → V) Subtype.val).det =
      (M.updateRow j (Pi.single j 1)).det := by
  let D := M.updateRow j (Pi.single j 1)
  have hd : D.toSquareBlockProp (fun v ↦ v = j) = 1 := by
    ext u v
    have huv : u = v := Subtype.ext (u.property.trans v.property.symm)
    rw [Matrix.one_apply, ite_eq_left huv]
    simp [D, toSquareBlockProp, u.property, v.property]
  have hm : D.toSquareBlockProp (fun v ↦ ¬v = j) =
      M.submatrix (Subtype.val : {v // v ≠ j} → V) Subtype.val := by
    ext u v
    simp [toSquareBlockProp, D, updateRow_apply, u.property]
  have hone (α : Type _) [Fintype α] [DecidableEq α] : (1 : Matrix α α ℝ).det = 1 := det_one
  rw [twoBlockTriangular_det' D (fun v ↦ v = j), hd, hm, hone, one_mul]
  intro u hu v hv
  simp [D, hu, hv]

private theorem adjugate_principal (M : Matrix V V ℝ) (j : V) (k h : {v // v ≠ j}) :
    (M.submatrix (Subtype.val : {v // v ≠ j} → V) Subtype.val).adjugate h k =
      ((M.updateRow j (Pi.single j 1)).updateRow k.val (Pi.single h.val 1)).det := by
  have hm : (M.submatrix (Subtype.val : {v // v ≠ j} → V) Subtype.val).updateRow k
      (Pi.single h 1) = (M.updateRow k.val (Pi.single h.val 1)).submatrix
        (Subtype.val : {v // v ≠ j} → V) Subtype.val := by
    ext u v
    simp only [updateRow_apply, submatrix_apply, Pi.single_apply, Subtype.val_inj]
  rw [adjugate_apply, hm, det_principal, updateRow_comm _ k.property]

variable (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℝ)

/-- Matrix of the jump generator for rates r. -/
def genMatrix : Matrix V V ℝ := -laplacian (fun v ↦ G.neighborFinset v) (fun _ u ↦ r u)

/-- Principal submatrix obtained by deleting j. -/
def reduced (j : V) : Matrix {v // v ≠ j} {v // v ≠ j} ℝ :=
  (genMatrix G r).submatrix Subtype.val Subtype.val

theorem genMatrix_mulVec (x : V → ℝ) : genMatrix G r *ᵥ x = gen G r x := by
  rw [genMatrix, neg_mulVec]
  funext v
  change -((∑ u ∈ G.neighborFinset v,
    r u • (Pi.single v 1 - Pi.single u 1 : V → ℝ)) ⬝ᵥ x) = _
  rw [sum_dotProduct, ← sum_neg_distrib]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [smul_dotProduct, sub_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul,
    smul_eq_mul, ← mul_neg, neg_sub]

private theorem card_delete (j : V) : Fintype.card {v // v ≠ j} = Fintype.card V - 1 :=
  (Fintype.card_subtype_compl (fun v ↦ v = j)).trans (by rw [Fintype.card_subtype_eq])

private theorem reduced_neg (j : V) :
    reduced G r j = -((laplacian (fun v ↦ G.neighborFinset v) (fun _ u ↦ r u)).submatrix
      (Subtype.val : {v // v ≠ j} → V) Subtype.val) := rfl

theorem det_reduced_edges (j : V) :
    (reduced G r j).det = (-1 : ℝ) ^ (Fintype.card V - 1) *
      treeSum (fun v ↦ G.neighborFinset v) (fun _ u ↦ r u) j := by
  rw [reduced_neg, det_neg, card_delete, det_principal, det_tree]

theorem cofactor_reduced_edges (j : V) (k h : {v // v ≠ j}) :
    (reduced G r j).adjugate h k = (-1 : ℝ) ^ Fintype.card V *
      forestSum (fun v ↦ G.neighborFinset v) (fun _ u ↦ r u) j k.val h.val := by
  have hn : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨_, _, k.property⟩
  have hs : (-1 : ℝ) ^ (Fintype.card V - 1 - 1) = (-1 : ℝ) ^ Fintype.card V := by
    conv_rhs => rw [show Fintype.card V = Fintype.card V - 1 - 1 + 2 by omega, pow_add]
    simp
  rw [reduced_neg, ← neg_one_smul ℝ, adjugate_smul, Matrix.smul_apply,
    smul_eq_mul, card_delete, hs, adjugate_principal, det_forest _ _ k.property.symm,
    forestSum_root _ _ k.property.symm, sub_zero]

end Poisson

end NonlinearVRJP
