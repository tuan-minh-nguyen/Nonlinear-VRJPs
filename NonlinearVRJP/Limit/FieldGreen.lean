/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.Resistance
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring

/-!
# Covariance and Dirichlet energy of the pinned field

In `paper/main.tex`, lines 170–173 and 2194–2198, we work with
conductance one on each edge. We ground the potential at ρ. We identify
the covariance matrix on the remaining vertices with the inverse of
the reduced graph Laplacian. We express the quadratic form of this
Laplacian as a sum over unoriented edges.
-/

public section

open Matrix Finset

namespace NonlinearVRJP

open Poisson

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma pinned_mulVec (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : V)
    (z : V → ℝ) (hz : z ρ = 0)
    (i : {v : V // v ≠ ρ}) :
    let L : Matrix {v : V // v ≠ ρ} {v : V // v ≠ ρ} ℝ :=
      (G.lapMatrix ℝ).submatrix Subtype.val Subtype.val
    (L *ᵥ (fun j ↦ z j)) i = (G.lapMatrix ℝ *ᵥ z) i := by
  intro L
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun v ↦ G.lapMatrix ℝ i v * z v) ρ,
    hz, mul_zero, zero_add]
  rfl

/-- For the Gaussian field pinned at ρ, the covariance of line 173 is the
inverse of the matrix obtained by deleting the row and column at ρ. -/
theorem pinned_laplacian_mul_covariance (hconn : G.Connected) (ρ : V) :
    let L : Matrix {v : V // v ≠ ρ} {v : V // v ≠ ρ} ℝ :=
      (G.lapMatrix ℝ).submatrix Subtype.val Subtype.val
    let r := effectiveResistance G (fun _ ↦ 1)
    let C := Matrix.of (fun i j : {v : V // v ≠ ρ} ↦ (r i ρ + r j ρ - r i j) / 2)
    L * C = 1 := by
  intro L r C
  have hr : ∀ _ : V, (0 : ℝ) < 1 := fun _ ↦ one_pos
  let U := potential hconn (r := fun _ ↦ 1) hr
  let z := fun j k ↦ U j ρ k - U j ρ ρ
  let B := Matrix.of (fun i j : {v : V // v ≠ ρ} ↦ z j i)
  have hb : L * B = 1 := by
    ext i j
    change (L *ᵥ (fun k ↦ z j k)) i = _
    rw [pinned_mulVec G ρ (z j) (sub_self _) i, G.lapMatrix_mulVec_apply', Matrix.one_apply]
    have h := laplacian_potential hconn (r := fun _ ↦ 1) hr j ρ i
    simp only [one_mul, ite_eq_right i.2, sub_zero, Subtype.val_inj] at h
    simpa only [z, U, sub_sub_sub_cancel_right] using h
  have hB : B.IsSymm := by
    rw [← Matrix.inv_eq_right_inv hb]
    exact ((G.isSymm_lapMatrix ℝ).submatrix _).inv
  suffices C = B by rwa [this]
  ext i j
  have he : z i j = z j i := hB.apply i j
  change (r i ρ + r j ρ - r i j) / 2 = z j i
  have hR (v w : V) : r v w = U v w v - U v w w :=
    effectiveResistance_eq_potential_sub hconn (r := fun _ ↦ 1) hr v w
  have hp (v : V) : U i j v = U i ρ v - U j ρ v := by
    unfold U potential
    ring
  rw [hR, hR, hR, hp, hp, show z j i = (z i j + z j i) / 2 by rw [he, add_self_div_two]]
  unfold z
  ring

private lemma sum_sq_sub_darts (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → ℝ) :
    (∑ i : V, ∑ j : V, if G.Adj i j then (z i - z j) ^ 2 else 0) =
      2 * ∑ e ∈ G.edgeFinset, Sym2.lift
        ⟨fun i j ↦ (z i - z j) ^ 2, fun i j ↦ sub_sq_comm (z i) (z j)⟩ e := by
  let f := Sym2.lift ⟨fun i j ↦ (z i - z j) ^ 2, fun i j ↦ sub_sq_comm (z i) (z j)⟩
  have hE : ∀ d ∈ (univ : Finset G.Dart), d.edge ∈ G.edgeFinset :=
    fun d _ ↦ SimpleGraph.mem_edgeFinset.mpr d.edge_mem
  calc
    _ = ∑ d : G.Dart, f d.edge := by
      rw [← Fintype.sum_prod_type' (fun i j ↦ if G.Adj i j then (z i - z j) ^ 2 else 0),
        ← sum_filter]
      refine sum_bij (fun p hp ↦ (⟨p, (mem_filter.mp hp).2⟩ : G.Dart))
        (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
      · exact fun _ _ _ _ h ↦ congrArg SimpleGraph.Dart.toProd h
      · exact fun d _ ↦ ⟨d.toProd, mem_filter.mpr ⟨mem_univ _, d.adj⟩, rfl⟩
      · exact fun _ _ ↦ rfl
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to' hE f, mul_sum]
      refine sum_congr rfl fun e he ↦ ?_
      rw [sum_const, G.dart_edge_fiber_card e (SimpleGraph.mem_edgeFinset.mp he), nsmul_eq_mul]
      norm_num [f]

/-- The quadratic form of the reduced Laplacian counts each unoriented
edge once, including the edges incident to ρ. -/
theorem pinned_laplacian_energy (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : V)
    (z : V → ℝ) (hz : z ρ = 0) :
    let L : Matrix {v : V // v ≠ ρ} {v : V // v ≠ ρ} ℝ :=
      (G.lapMatrix ℝ).submatrix Subtype.val Subtype.val
    let x := fun i : {v : V // v ≠ ρ} ↦ z i
    x ⬝ᵥ (L *ᵥ x) = ∑ e ∈ G.edgeFinset, Sym2.lift
      ⟨fun i j ↦ (z i - z j) ^ 2, fun i j ↦ sub_sq_comm (z i) (z j)⟩ e := by
  intro L x
  calc
    _ = z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z) := by
      rw [dotProduct, dotProduct,
        Fintype.sum_eq_add_sum_subtype_ne (fun i ↦ z i * (G.lapMatrix ℝ *ᵥ z) i) ρ,
        hz, zero_mul, zero_add]
      exact sum_congr rfl fun i _ ↦ congrArg (z i * ·) (pinned_mulVec G ρ z hz i)
    _ = _ := by
      rw [← Matrix.toLinearMap₂'_apply', SimpleGraph.lapMatrix_toLinearMap₂' ℝ G z, sum_sq_sub_darts,
        mul_div_cancel_left₀ _ two_ne_zero]

end NonlinearVRJP
