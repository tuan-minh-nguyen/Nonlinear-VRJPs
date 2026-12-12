/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Appendix.ParentMatrix

/-!
# Root rows in the directed matrix-tree theorem

For Proposition A.1 of `paper/main.tex`, lines 2349–2357, we move a unit row along the
path to its root. For two roots we count a transposition with sign minus one.
-/

@[expose] public section

noncomputable section

open Matrix Finset Function

namespace NonlinearVRJP

namespace DirectedForest

variable {V : Type*} [DecidableEq V] [Fintype V]
variable {S : Finset V} {p : V → V} {i j k h : V}

theorem det_follow_path (hp : ∀ v ∈ S, p v = v) (hi : i ∈ S)
    (M : Matrix V V ℝ) (hM : ∀ v ∉ S, M v = Pi.single v 1 - Pi.single (p v) 1)
    (hj : Reaches p j k) :
    (M.updateRow i (Pi.single j 1)).det = (M.updateRow i (Pi.single k 1)).det := by
  obtain ⟨n, rfl⟩ := hj
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    generalize p^[n] j = x
    by_cases hx : x ∈ S
    · rw [hp x hx]
    have e : Pi.single x (1 : ℝ) = M x + Pi.single (p x) 1 := by
      rw [hM x hx, sub_add_cancel]
    rw [e, det_updateRow_add, det_updateRow_eq_zero (show x ≠ i from
      fun he ↦ hx (he.symm ▸ hi)), zero_add]

theorem det_one_root (hp : p i = i) (hr : Rooted {i} p) (j : V) :
    ((parentMatrix {i} p).updateRow i (Pi.single j 1)).det = 1 := by
  have hj : Reaches p j i := by simpa [Reaches] using hr j
  rw [det_follow_path (S := {i}) (by simpa using hp) (mem_singleton_self _) _
    (fun v hv ↦ by funext u; simp only [parentMatrix, of_apply, ite_eq_right hv]) hj]
  have e : Pi.single i (1 : ℝ) = parentMatrix {i} p i := by funext u; simp [parentMatrix]
  rw [e, updateRow_eq_self, det_parentMatrix hr]

open scoped Classical in
theorem det_two_roots (hi : i ≠ k) (hp : ∀ v ∈ ({i, k} : Finset V), p v = v)
    (hr : Rooted {i, k} p) (j h : V) :
    (((parentMatrix {i, k} p).updateRow i (Pi.single j 1)).updateRow k
      (Pi.single h 1)).det =
    (if Reaches p h k then (1 : ℝ) else 0) - (if Reaches p j k then 1 else 0) := by
  let M := parentMatrix {i, k} p
  have main : M.det = 1 := det_parentMatrix hr
  have ri : M i = Pi.single i 1 := by funext u; simp [M, parentMatrix]
  have rk : M k = Pi.single k 1 := by funext u; simp [M, parentMatrix]
  have move (v : V) : Reaches p v (if Reaches p v k then k else i) := by
    split
    · assumption
    next hne =>
      obtain ⟨n, hn⟩ := hr v
      rcases mem_insert.mp hn with he | he
      · exact ⟨n, he⟩
      exact (hne ⟨n, mem_singleton.mp he⟩).elim
  have rows (u v : V) (hu : u ∈ ({i, k} : Finset V)) (x) (hx : x ∉ ({i, k} : Finset V)) :
      M.updateRow u (Pi.single v 1) x = Pi.single x 1 - Pi.single (p x) 1 := by
    rw [updateRow_ne (show x ≠ u from fun e ↦ hx (e.symm ▸ hu))]
    funext u
    simp only [M, parentMatrix, of_apply, ite_eq_right hx]
  have hiS : i ∈ ({i, k} : Finset V) := by simp
  have hkS : k ∈ ({i, k} : Finset V) := by simp
  rw [det_follow_path hp hkS _ (rows i j hiS) (move h), updateRow_comm _ hi,
    det_follow_path hp hiS _ (rows k _ hkS) (move j)]
  by_cases hh : Reaches p h k <;> by_cases hj : Reaches p j k <;> simp only [hh, hj,
    ite_true, ite_false, sub_self, sub_zero, zero_sub]
  · apply det_zero_of_row_eq hi
    rw [updateRow_self, updateRow_ne hi.symm, updateRow_self]
  · rw [← rk, updateRow_eq_self, ← ri, updateRow_eq_self, main]
  · have he : (M.updateRow k (Pi.single i 1)).updateRow i (Pi.single k 1) =
        M.submatrix (Equiv.swap i k) id := by
      ext a b
      by_cases ha : a = i
      · subst a
        simp [rk]
      by_cases hb : a = k
      · subst a
        simp [hi.symm, ri]
      simp [updateRow_apply, ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]
    rw [he, det_permute, Equiv.Perm.sign_swap hi, main]
    simp
  · apply det_zero_of_row_eq hi
    rw [updateRow_self, updateRow_ne hi.symm, updateRow_self]

end DirectedForest

end NonlinearVRJP
