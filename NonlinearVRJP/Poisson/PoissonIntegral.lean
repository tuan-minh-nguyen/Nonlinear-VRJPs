/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.DirichletInverse
public import NonlinearVRJP.Poisson.Semigroup
public import NonlinearVRJP.Poisson.GeneratorMinor

/-!
# Identification of the Poisson integral

For Proposition 4.2, `paper/main.tex`, lines 664–694, we identify the semigroup integral
of an irreducible generator with the inverse formula, including the diagonal case.
For the rates in Section 5, lines 836–860 and 913–916, we identify this integral with
the explicit solution used in the localisation and averaging proofs.
-/

@[expose] public section

noncomputable section

open Matrix Finset Function

namespace NonlinearVRJP

namespace Poisson

open NormedSpace MeasureTheory Set
open scoped Matrix.Norms.Operator

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Matrix V V ℝ} {π : V → ℝ}

/-- The matrix Q in Proposition 4.2. -/
def poissonIntegral (H : Matrix V V ℝ) (π : V → ℝ) : Matrix V V ℝ :=
  ∫ t in Ioi (0 : ℝ), (Matrix.of fun _ j ↦ π j) - exp (t • H)

section
variable [Nonempty V] (hpos : ∀ i j, i ≠ j → 0 ≤ H i j) (hs : ∀ i, ∑ j, H i j = 0)
    (hirr : ∀ i j, Relation.ReflTransGen (fun i j ↦ 0 < H i j) i j)
    (hp : ∀ i, 0 ≤ π i) (ht : ∑ i, π i = 1) (hπH : ∀ j, ∑ i, π i * H i j = 0)

include hpos hs hirr hp ht hπH

/-- Proposition 4.2, arbitrary entry. -/
theorem poissonIntegral_apply (i j : V) :
    poissonIntegral H π i j = π j *
      ∑ k : {v // v ≠ j}, (π k.val - if k.val = i then 1 else 0) *
        ((deletedGenerator H j)⁻¹ *ᵥ (fun _ ↦ (1 : ℝ))) k := by
  obtain ⟨_, he, hc, _⟩ := semigroup_poisson_identities hpos hs hirr hp ht hπH
  exact centered_poisson_formula hpos hs hirr ht he hc i j

/-- Proposition 4.2, diagonal entry. -/
theorem poissonIntegral_diag (j : V) :
    poissonIntegral H π j j = π j * ∑ k : {v // v ≠ j}, π k.val *
      ((deletedGenerator H j)⁻¹ *ᵥ (fun _ ↦ (1 : ℝ))) k := by
  rw [poissonIntegral_apply hpos hs hirr hp ht hπH]
  congr 1
  exact sum_congr rfl fun k _ ↦ by rw [ite_eq_right k.property, sub_zero]

end

variable {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → ℝ}

private theorem genMatrix_col (r : V → ℝ) (i j : V) :
    genMatrix G r i j = gen G r (Pi.single j 1) i := by
  rw [← genMatrix_mulVec]
  exact (dotProduct_single_one _ _).symm

private theorem genMatrix_offdiag (r : V → ℝ) {i j : V} (h : i ≠ j) :
    genMatrix G r i j = if G.Adj i j then r j else 0 := by
  rw [genMatrix_col, gen]
  simp [Pi.single_apply, h, mul_ite, SimpleGraph.mem_neighborFinset]

/-- For the VRJP, the function used in Section 5 agrees entrywise with the
matrix defined by the semigroup integral. -/
theorem poissonQ_eq_integral [Nonempty V] (hconn : G.Connected) (hr : ∀ v, 0 < r v) (i j : V) :
    poissonQ hconn hr i j = poissonIntegral (genMatrix G r) (invariant r) i j := by
  have hpos (a b : V) (hab : a ≠ b) : 0 ≤ genMatrix G r a b := by
    rw [genMatrix_offdiag r hab]
    split <;> [exact (hr _).le; exact le_rfl]
  have hs (a) : ∑ b, genMatrix G r a b = 0 := by
    have he := congrFun (genMatrix_mulVec G r (fun _ ↦ 1)) a
    simpa [mulVec, dotProduct, gen_const] using he
  have hirr (a b) : Relation.ReflTransGen (fun i j ↦ 0 < genMatrix G r i j) a b := by
    have h := (G.reachable_iff_reflTransGen a b).mp (hconn a b)
    induction h with
    | refl => exact .refl
    | tail _ hadj ih =>
      exact .tail ih (by rw [genMatrix_offdiag r hadj.ne, ite_eq_left hadj]; exact hr _)
  have hπH (b) : ∑ a, invariant r a * genMatrix G r a b = 0 := by
    simp_rw [genMatrix_col]
    exact sum_invariant_mul_gen r (Pi.single b 1)
  let Q : Matrix V V ℝ := .of (poissonQ hconn hr)
  let P : Matrix V V ℝ := .of fun _ v ↦ invariant r v
  have he : genMatrix G r * Q = 1 - P := by
    ext a b
    have he' := congrFun (genMatrix_mulVec G r (fun v ↦ poissonQ hconn hr v b)) a
    exact he'.trans (gen_poissonQ hconn hr a b)
  have hc : P * Q = 0 := by
    ext a b
    exact sum_invariant_mul_poissonQ hconn hr b
  rw [poissonIntegral_apply hpos hs hirr (fun v ↦ (invariant_pos r hr v).le)
    (sum_invariant r hr) hπH]
  exact centered_poisson_formula hpos hs hirr (sum_invariant r hr) he hc i j

end Poisson

end NonlinearVRJP
