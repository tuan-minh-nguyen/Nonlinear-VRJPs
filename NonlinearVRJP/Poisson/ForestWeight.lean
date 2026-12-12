/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.GeneratorMinor

/-!
# Tree and forest formulas for the reduced generator

Proposition 5.3, `paper/main.tex`, lines 974–994. We count both incoming and outgoing
edges in the degree. For an isolated root the exponent in the product is minus one,
so we take integer powers.
-/

@[expose] public section

noncomputable section

open Matrix Finset Function

namespace NonlinearVRJP

open DirectedForest

namespace Poisson

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Number of children plus the edge to the parent at a non-root. -/
def forestDegree (S : Finset V) (p : V → V) (v : V) : ℕ :=
  (((univ.filter fun u ↦ u ∉ S).filter fun u ↦ p u = v).card) + if v ∈ S then 0 else 1

theorem weight_eq_degree {r : V → ℝ} (hr : ∀ v, 0 < r v) (S : Finset V) (p : V → V) :
    weight (fun _ u ↦ r u) S p =
      (∏ v ∈ S, r v) * ∏ v, r v ^ ((forestDegree S p v : ℤ) - 1) := by
  let U := univ.filter fun u ↦ u ∉ S
  have he : weight (fun _ u ↦ r u) S p = ∏ u ∈ U, r (p u) := by
    simp [U, prod_filter, weight, ite_not]
  have hs : (∏ v ∈ S, r v) = ∏ v, if v ∈ S then r v else 1 := by
    rw [← prod_filter]
    simp
  rw [he, ← prod_fiberwise U p, hs, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ ↦ ?_
  rw [prod_congr rfl (g := fun _ ↦ r v) (fun u hu ↦ congrArg r (mem_filter.mp hu).2),
    prod_const]
  by_cases hv : v ∈ S
  · simp only [forestDegree, U, ite_eq_left hv, add_zero, zpow_sub₀ (hr v).ne', zpow_one,
      zpow_natCast, mul_div_cancel₀ _ (hr v).ne']
  simp [forestDegree, U, hv]

variable (G : SimpleGraph V) [DecidableRel G.Adj] {r : V → ℝ}

/-- Proposition 5.3, determinant of the reduced generator. -/
theorem det_reduced (hr : ∀ v, 0 < r v) (j : V) :
    (reduced G r j).det = (-1 : ℝ) ^ (Fintype.card V - 1) *
      ∑ p ∈ forests (fun v ↦ G.neighborFinset v) {j},
        r j * ∏ v, r v ^ ((forestDegree {j} p v : ℤ) - 1) := by
  simp only [det_reduced_edges, treeSum, weight_eq_degree hr, prod_singleton]

open scoped Classical in
/-- Proposition 5.3, cofactor at row k and column h. -/
theorem cofactor_reduced (hr : ∀ v, 0 < r v) (j : V) (k h : {v // v ≠ j}) :
    (reduced G r j).adjugate h k = (-1 : ℝ) ^ Fintype.card V *
      ∑ p ∈ (forests (fun v ↦ G.neighborFinset v) {j, k.val}).filter
          (fun p ↦ Reaches p h.val k.val),
        r k.val * r j * ∏ v, r v ^ ((forestDegree {j, k.val} p v : ℤ) - 1) := by
  have hne : j ∉ ({k.val} : Finset V) := by simpa using k.property.symm
  simp only [cofactor_reduced_edges, forestSum, weight_eq_degree hr, prod_insert hne,
    prod_singleton, mul_comm (r j) (r k.val)]

end Poisson

end NonlinearVRJP
