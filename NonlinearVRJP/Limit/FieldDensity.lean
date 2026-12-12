/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Limit.GaussianDensity
public import NonlinearVRJP.Limit.FieldGreen

/-!
# The density of the Gaussian free field pinned at the starting vertex

For unit conductances in Corollary 1.4 (`paper/main.tex`, lines 170–173),
we restrict the centred Gaussian vector to the vertices other than ρ.
We compute the inverse of its covariance matrix and write the quadratic
form as the sum of squared differences in line 171.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open Matrix
open scoped ENNReal NNReal

namespace NonlinearVRJP

variable {V Ω : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  [MeasurableSpace Ω] {P : Measure Ω} {ψ : Ω → V → ℝ}

/-- We set the field to zero at ρ and sum the squared differences over the
unoriented edges. Each edge occurs once. -/
@[expose] noncomputable def pinnedEnergy (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : V) (x : {v : V // v ≠ ρ} → ℝ) : ℝ :=
  let z := fun i ↦ if h : i ≠ ρ then x ⟨i, h⟩ else 0
  ∑ e ∈ G.edgeFinset, Sym2.lift
    ⟨fun i j ↦ (z i - z j) ^ 2, fun i j ↦ sub_sq_comm (z i) (z j)⟩ e

/-- The law off ρ has the stated density with respect to product
Lebesgue measure. The normalising constant is strictly positive. -/
theorem pinned_density_of_covariance (hconn : G.Connected) (ρ : V)
    (hψ : HasGaussianLaw ψ P) (hp : ∀ i, (∫ ω, ψ ω i ∂P) = 0)
    (hcov : ∀ i j, let R := effectiveResistance G (fun _ ↦ 1)
      (∫ ω, ψ ω i * ψ ω j ∂P) = (R i ρ + R j ρ - R i j) / 2) :
    ∃ c > (0 : ℝ), P.map (fun ω (i : {v : V // v ≠ ρ}) ↦ ψ ω i) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (c * Real.exp (-pinnedEnergy G ρ x / 2))) := by
  let I := {v : V // v ≠ ρ}
  let R := effectiveResistance G (fun _ ↦ 1)
  let C := Matrix.of (fun i j : I ↦ (R i ρ + R j ρ - R i j) / 2)
  let L : Matrix I I ℝ := (G.lapMatrix ℝ).submatrix Subtype.val Subtype.val
  have hinv : L * C = 1 := pinned_laplacian_mul_covariance hconn ρ
  let F : (V → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun i ↦ .proj (i : V)
  have hg : HasGaussianLaw (fun ω (i : I) ↦ ψ ω i) P := hψ.map_fun F
  obtain ⟨c, hc, h⟩ := gaussian_density_of_covariance (C := C) hg
    (fun i ↦ hp i) (fun i j ↦ hcov i j) (Matrix.isUnit_det_of_left_inverse hinv)
  refine ⟨c, hc, h.trans ?_⟩
  rw [Matrix.inv_eq_left_inv hinv]
  congr 1
  funext x
  let z := fun i ↦ if h : i ≠ ρ then x ⟨i, h⟩ else 0
  have hz : z ρ = 0 := by simp [z]
  have he : x = fun i : I ↦ z i := by
    funext i
    simp [z, i.property]
  have hq : x ⬝ᵥ (L *ᵥ x) = pinnedEnergy G ρ x := by
    calc
      _ = (fun i : I ↦ z i) ⬝ᵥ (L *ᵥ fun i : I ↦ z i) :=
        congrArg (fun w ↦ w ⬝ᵥ (L *ᵥ w)) he
      _ = _ := pinned_laplacian_energy G ρ z hz
  rw [hq]

end NonlinearVRJP
