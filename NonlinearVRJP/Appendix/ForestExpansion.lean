/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Appendix.RootRows
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Expansion of the outgoing Laplacian

For Proposition A.1 of `paper/main.tex`, lines 2330–2357, we expand each row outside the
root set over the possible outgoing edges. The root rows are arbitrary.
-/

@[expose] public section

noncomputable section

open Matrix Finset Function

namespace NonlinearVRJP

namespace DirectedForest

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Each non-root has exactly one outgoing edge, and the roots are fixed. -/
def choices (A : V → Finset V) (S : Finset V) : Finset (V → V) :=
  Fintype.piFinset fun v ↦ if v ∈ S then {v} else A v

open scoped Classical in
/-- Directed spanning forests with prescribed roots. -/
def forests (A : V → Finset V) (S : Finset V) : Finset (V → V) :=
  (choices A S).filter (Rooted S)

/-- Product over all directed edges of the forest. -/
def weight (w : V → V → ℝ) (S : Finset V) (p : V → V) : ℝ :=
  ∏ v, if v ∈ S then 1 else w v (p v)

/-- An edge from v to u contributes its weight times the difference of two unit rows. -/
def laplacian (A : V → Finset V) (w : V → V → ℝ) : Matrix V V ℝ :=
  .of fun v ↦ ∑ u ∈ A v, w v u • (Pi.single v 1 - Pi.single u 1 : V → ℝ)

theorem mem_forests {A : V → Finset V} {S : Finset V} {p : V → V} :
    p ∈ forests A S ↔ (∀ v ∈ S, p v = v) ∧ (∀ v ∉ S, p v ∈ A v) ∧ Rooted S p := by
  classical
  rw [forests, mem_filter, choices, Fintype.mem_piFinset]
  constructor
  · rintro ⟨hp, hr⟩
    exact ⟨fun v hv ↦ by simpa [hv] using hp v, fun v hv ↦ by simpa [hv] using hp v, hr⟩
  · rintro ⟨hp, ha, hr⟩
    exact ⟨fun v ↦ by split <;> [exact mem_singleton.mpr (hp v ‹_›); exact ha v ‹_›], hr⟩

theorem det_expansion (A : V → Finset V) (w : V → V → ℝ) (S : Finset V)
    (M : Matrix V V ℝ) (hM : ∀ v ∉ S, M v = laplacian A w v)
    (D : (V → V) → Matrix V V ℝ)
    (hs : ∀ p, ∀ v ∈ S, D p v = M v)
    (hd : ∀ p, ∀ v ∉ S, D p v = Pi.single v 1 - Pi.single (p v) 1) :
    M.det = ∑ p ∈ forests A S, weight w S p * (D p).det := by
  classical
  let f := (detRowAlternating (n := V) (R := ℝ)).toMultilinearMap
  let B := fun v ↦ if v ∈ S then {v} else A v
  let g := fun v u ↦ if v ∈ S then M v else
    w v u • (Pi.single v 1 - Pi.single u 1 : V → ℝ)
  have he : (fun v ↦ ∑ u ∈ B v, g v u) = (fun v ↦ M v) := by
    funext v
    by_cases hv : v ∈ S
    · simp [B, g, hv]
    rw [hM v hv]
    simp only [B, g, ite_eq_right hv]
    rfl
  change f M = _
  refine (congrArg f he.symm).trans ?_
  rw [f.map_sum_finset g B, forests, sum_filter]
  refine sum_congr rfl fun p _ ↦ ?_
  let c := fun v ↦ if v ∈ S then (1 : ℝ) else w v (p v)
  have hg : (fun v ↦ g v (p v)) = fun v ↦ c v • D p v := by
    funext v
    by_cases hv : v ∈ S
    · simp [c, g, hv, hs p v hv]
    simp [c, g, hv, hd p v hv]
  rw [hg, f.map_smul_univ c (D p)]
  change weight w S p * (D p).det = _
  split
  · rfl
  next h => rw [det_zero_of_not_rooted h (D p) (hd p), mul_zero]

end DirectedForest

end NonlinearVRJP
