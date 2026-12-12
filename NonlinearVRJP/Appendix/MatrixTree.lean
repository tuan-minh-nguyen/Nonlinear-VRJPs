/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Appendix.ForestExpansion

/-!
# Matrix-tree theorem for weighted directed graphs

Proposition A.1 of `paper/main.tex`, lines 2349–2357, citing Tutte (1984), §§VI.5–VI.6.
We first evaluate both determinants by replacing rows. On Fin (n+1) we also prove
the formulas with the indicated rows and columns deleted.
-/

@[expose] public section

noncomputable section

open Matrix Finset Function

namespace NonlinearVRJP

namespace DirectedForest

variable {V : Type*} [DecidableEq V] [Fintype V] (A : V → Finset V) (w : V → V → ℝ)

/-- Sum over trees oriented towards i. -/
def treeSum (i : V) : ℝ := ∑ p ∈ forests A {i}, weight w {i} p

open scoped Classical in
/-- Sum over forests rooted at i and k in which the path from h ends at k. -/
def forestSum (i k h : V) : ℝ :=
  ∑ p ∈ (forests A {i, k}).filter (fun p ↦ Reaches p h k), weight w {i, k} p

theorem forestSum_root {i k : V} (hi : i ≠ k) : forestSum A w i k i = 0 := by
  classical
  apply sum_eq_zero
  intro p hp
  obtain ⟨hf, n, hn⟩ := mem_filter.mp hp
  have hi' : IsFixedPt p i := (mem_forests.mp hf).1 i (by simp)
  exact (hi ((hi'.iterate n).symm.trans hn)).elim

theorem det_tree (i j : V) :
    ((laplacian A w).updateRow i (Pi.single j 1)).det = treeSum A w i := by
  rw [det_expansion A w {i} _ (fun v hv ↦ updateRow_ne (by simpa using hv))
    (fun p ↦ (parentMatrix {i} p).updateRow i (Pi.single j 1))]
  · refine sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hf, _, hr⟩ := mem_forests.mp hp
    rw [det_one_root (hf i (by simp)) hr, mul_one]
  · intro p v hv
    rw [mem_singleton.mp hv, updateRow_self, updateRow_self]
  · intro p v hv
    rw [updateRow_ne (by simpa using hv)]
    funext u
    simp only [parentMatrix, of_apply, ite_eq_right hv]

theorem det_forest {i k : V} (hi : i ≠ k) (j h : V) :
    (((laplacian A w).updateRow i (Pi.single j 1)).updateRow k (Pi.single h 1)).det =
    forestSum A w i k h - forestSum A w i k j := by
  classical
  rw [det_expansion A w {i, k} _ _
    (fun p ↦ ((parentMatrix {i, k} p).updateRow i (Pi.single j 1)).updateRow k
      (Pi.single h 1))]
  · rw [forestSum, forestSum, sum_filter, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hf, _, hr⟩ := mem_forests.mp hp
    rw [det_two_roots hi hf hr, mul_sub, mul_ite, mul_ite, mul_one, mul_zero]
  · intro p v hv
    rcases mem_insert.mp hv with e | e
    · rw [e, updateRow_ne hi, updateRow_ne hi, updateRow_self, updateRow_self]
    rw [mem_singleton.mp e, updateRow_self, updateRow_self]
  · intro p v hv
    have hne := hv
    simp only [mem_insert, mem_singleton, not_or] at hne
    rw [updateRow_ne hne.2, updateRow_ne hne.1]
    funext u
    simp only [parentMatrix, of_apply, ite_eq_right hv]
  · intro v hv
    simp only [mem_insert, mem_singleton, not_or] at hv
    rw [updateRow_ne hv.2, updateRow_ne hv.1]

variable {n : ℕ} (B : Fin (n+1) → Finset (Fin (n+1))) (a : Fin (n+1) → Fin (n+1) → ℝ)

private theorem delete_eq (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (i j : Fin (n+1)) :
    (M.submatrix i.succAbove j.succAbove).det =
      (-1 : ℝ) ^ (i.val + j.val) * (M.updateRow i (Pi.single j 1)).det := by
  rw [← adjugate_apply, adjugate_fin_succ_eq_det_submatrix, ← mul_assoc, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_mul]

/-- Proposition A.1, first identity. -/
theorem det_delete (i j : Fin (n+1)) :
    ((laplacian B a).submatrix i.succAbove j.succAbove).det =
      (-1 : ℝ) ^ (i.val + j.val) * treeSum B a i := by
  rw [delete_eq, det_tree]

/-- Proposition A.1, second identity. The cofactor at row k and column h is
the entry at row h and column k of the adjugate. -/
theorem cofactor_delete (i j : Fin (n+1)) (k h : Fin n) :
    ((laplacian B a).submatrix i.succAbove j.succAbove).adjugate h k =
      (-1 : ℝ) ^ (i.val + j.val) *
        (forestSum B a i (i.succAbove k) (j.succAbove h) -
          forestSum B a i (i.succAbove k) j) := by
  let M := laplacian B a
  have hm : (M.submatrix i.succAbove j.succAbove).updateRow k (Pi.single h 1) =
      (M.updateRow (i.succAbove k) (Pi.single (j.succAbove h) 1)).submatrix
        i.succAbove j.succAbove := by
    ext u v
    simp only [updateRow_apply, submatrix_apply, Pi.single_apply,
      Fin.succAbove_right_injective.eq_iff]
  rw [adjugate_apply, hm, delete_eq, updateRow_comm _ (Fin.succAbove_ne i k),
    det_forest B a (Fin.succAbove_ne i k).symm]

end DirectedForest

end NonlinearVRJP
