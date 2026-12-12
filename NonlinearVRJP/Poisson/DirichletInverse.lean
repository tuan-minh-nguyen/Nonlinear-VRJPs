/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Poisson equation with one vertex removed

For Proposition 4.2 in `paper/main.tex`, lines 664–694 and 782–814, we first prove
invertibility by the maximum principle. We then solve for the entries of any
centred solution of the Poisson equation on a finite irreducible chain.
-/

@[expose] public section

noncomputable section

open Matrix Finset Function

namespace NonlinearVRJP

namespace Poisson

variable {V : Type*} [Fintype V] [DecidableEq V] {H Q : Matrix V V ℝ} {π : V → ℝ}

private theorem sum_omit (j : V) (f : V → ℝ) (hf : f j = 0) :
    ∑ i : {v // v ≠ j}, f i = ∑ i, f i := by
  rw [← Finset.sum_subtype (univ.erase j) (by simp) f,
    ← add_sum_erase _ f (mem_univ j), hf, zero_add]

/-- The generator restricted to the complement of j. -/
def deletedGenerator (H : Matrix V V ℝ) (j : V) : Matrix {v // v ≠ j} {v // v ≠ j} ℝ :=
  H.submatrix Subtype.val Subtype.val

private theorem deleted_mulVec (H : Matrix V V ℝ) {j : V} (x : V → ℝ) (hx : x j = 0)
    (i : {v // v ≠ j}) :
    (deletedGenerator H j *ᵥ fun v ↦ x v.val) i = (H *ᵥ x) i.val :=
  sum_omit j (fun k ↦ H i.val k * x k) (by simp [hx])

private theorem nonpos_of_harmonic
    (hpos : ∀ i j, i ≠ j → 0 ≤ H i j) (hs : ∀ i, ∑ j, H i j = 0)
    (hirr : ∀ i j, Relation.ReflTransGen (fun i j ↦ 0 < H i j) i j)
    {j : V} {x : V → ℝ} (hx : x j = 0) (he : ∀ i, i ≠ j → (H *ᵥ x) i = 0) (v : V) :
    x v ≤ 0 := by
  have : Nonempty V := ⟨j⟩
  obtain ⟨a, ha⟩ := Finite.exists_max x
  by_contra! hv
  have hp := hv.trans_le (ha v)
  have hstep (u w : V) (hu : x u = x a) (hw : 0 < H u w) : x w = x a := by
    have huj : u ≠ j := by rintro rfl; exact hp.ne (hx.symm.trans hu)
    have he' : ∑ k, H u k * (x k - x u) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, zero_mul, sub_zero]
      exact he u huj
    have hn (k) (_ : k ∈ univ) : H u k * (x k - x u) ≤ 0 := by
      by_cases hk : u = k
      · simp [hk]
      exact mul_nonpos_of_nonneg_of_nonpos (hpos u k hk) (sub_nonpos.mpr ((ha k).trans_eq hu.symm))
    have h0 := (sum_eq_zero_iff_of_nonpos hn).mp he' w (mem_univ _)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hw.ne')).trans hu
  have hall (u) (h : Relation.ReflTransGen (fun i j ↦ 0 < H i j) a u) : x u = x a := by
    induction h with
    | refl => rfl
    | tail _ hw ih => exact hstep _ _ ih hw
  exact hp.ne (hx.symm.trans (hall j (hirr a j)))

theorem isUnit_deletedGenerator
    (hpos : ∀ i j, i ≠ j → 0 ≤ H i j) (hs : ∀ i, ∑ j, H i j = 0)
    (hirr : ∀ i j, Relation.ReflTransGen (fun i j ↦ 0 < H i j) i j) (j : V) :
    IsUnit (deletedGenerator H j) := by
  refine mulVec_injective_iff_isUnit.mp ?_
  intro u v he
  let x := fun i ↦ if h : i = j then (0 : ℝ) else (u - v) ⟨i, h⟩
  have hx : x j = 0 := by simp [x]
  have hres : (fun i : {i // i ≠ j} ↦ x i.val) = u - v := by
    funext i
    simp [x, i.property]
  have h0 (i) (hi : i ≠ j) : (H *ᵥ x) i = 0 := by
    have h := deleted_mulVec H x hx ⟨i, hi⟩
    rw [hres, mulVec_sub, he, sub_self] at h
    exact h.symm
  have hn (i) (hi : i ≠ j) : (H *ᵥ (-x)) i = 0 := by
    rw [mulVec_neg, Pi.neg_apply, h0 i hi, neg_zero]
  have hz : x = 0 := by
    funext i
    exact le_antisymm (nonpos_of_harmonic hpos hs hirr hx h0 i)
      (neg_nonpos.mp (nonpos_of_harmonic hpos hs hirr (by simp [hx]) hn i))
  apply sub_eq_zero.mp
  rw [← hres, hz]
  rfl

/-- The differences within a column solve the reduced system with constant right-hand side. -/
theorem poisson_column (hs : ∀ i, ∑ j, H i j = 0)
    (he : H * Q = 1 - Matrix.of (fun _ j ↦ π j)) (j : V) :
    deletedGenerator H j *ᵥ (fun k ↦ Q j j - Q k.val j) = fun _ ↦ π j := by
  funext i
  let x := fun k ↦ Q j j - Q k j
  rw [deleted_mulVec H x (by simp [x] : x j = 0)]
  have hq := congrArg (fun M : Matrix V V ℝ ↦ M i.val j) he
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, ite_eq_right i.property,
    Matrix.of_apply, zero_sub] at hq
  change ∑ k, H i.val k * (Q j j - Q k j) = _
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, hq, zero_mul, zero_sub, neg_neg]

/-- Formula in Proposition 4.2 for a centred solution. We sum over the vertices
other than j and multiply by the inverse reduced generator applied to ones. -/
theorem centered_poisson_formula
    (hpos : ∀ i j, i ≠ j → 0 ≤ H i j) (hs : ∀ i, ∑ j, H i j = 0)
    (hirr : ∀ i j, Relation.ReflTransGen (fun i j ↦ 0 < H i j) i j)
    (ht : ∑ i, π i = 1)
    (he : H * Q = 1 - Matrix.of (fun _ j ↦ π j))
    (hc : Matrix.of (fun (_ : V) j ↦ π j) * Q = 0) (i j : V) :
    Q i j = π j * ∑ k : {v // v ≠ j}, (π k.val - if k.val = i then 1 else 0) *
      ((deletedGenerator H j)⁻¹ *ᵥ (fun _ ↦ (1 : ℝ))) k := by
  let D := deletedGenerator H j
  have hD : IsUnit D.det := (D.isUnit_iff_isUnit_det).mp (isUnit_deletedGenerator hpos hs hirr j)
  have hq : (fun k : {v // v ≠ j} ↦ Q j j - Q k.val j) =
      π j • (D⁻¹ *ᵥ (fun _ ↦ (1 : ℝ))) := by
    rw [← mulVec_smul, show π j • (fun _ : {v // v ≠ j} ↦ (1 : ℝ)) = fun _ ↦ π j by
      funext; simp, ← poisson_column hs he j, mulVec_mulVec, nonsing_inv_mul D hD, one_mulVec]
  have hzero : ∑ k, π k * Q k j = 0 := by
    simpa [Matrix.mul_apply] using congrArg (fun M : Matrix V V ℝ ↦ M i j) hc
  let f := fun k ↦ (π k - if k = i then 1 else 0) * (Q j j - Q k j)
  have hf : ∑ k, f k = Q i j := by
    simp only [f, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
      ite_true]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ht, hzero]
    ring
  rw [← hf, ← sum_omit j f (by simp [f]), mul_sum]
  apply sum_congr rfl
  intro k _
  change (π k.val - if k.val = i then 1 else 0) * (Q j j - Q k.val j) = _
  rw [congrFun hq k, Pi.smul_apply, smul_eq_mul, mul_left_comm]

end Poisson

end NonlinearVRJP
