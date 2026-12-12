/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.PhiSmooth
public import NonlinearVRJP.Poisson.PhiDerivative
public import NonlinearVRJP.Poisson.ReciprocalTime
public import NonlinearVRJP.Construction.Occupation

/-!
# Decomposition of the reciprocal-weight integrals

We prove Proposition 5.1(b) and Proposition 5.2 (`paper/main.tex`, lines
824–959) for the exponential clock construction on a finite graph.
We evaluate the spatial part of the generator by the Poisson equation and
integrate over successive holding intervals. We define the compensated
process by the formula in the manuscript. The martingale and predictable
quadratic variation assertions of Proposition 5.1(a) are separate.
-/

@[expose] public section
noncomputable section

open Finset Filter MeasureTheory Set

namespace NonlinearVRJP

open Poisson

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [G.LocallyFinite] [DecidableRel G.Adj]
  (hG : ∀ v, (G.neighborSet v).Nonempty) (c : ℝ) (w : ℝ → ℝ) (ℓ : V → ℝ)
  (ρ : V) (χ : G.Dart → ℕ → ℝ)

local notation "X" => position hG w ℓ ρ χ
local notation "L" => localTime hG w ℓ ρ χ

/-- The integral Aᵢⱼ of the local time derivative, lines 875–876. -/
def phiDrift (i j : V) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, phiPartial G c w i j (X u) (fun v ↦ L v u)

/-- The process Mᵢⱼ in line 874, with both parts of the generator in the
compensator. The initial value of the process X is ρ. -/
def compensatedPhi (i j : V) (t : ℝ) : ℝ :=
  phiAt G (fun v ↦ w (L v t)) i j (X t) - phiAt G (fun v ↦ w (ℓ v)) i j ρ -
    ∫ u in (0 : ℝ)..t,
      phiPartial G c w i j (X u) (fun v ↦ L v u) +
        gen G (fun v ↦ w (L v u)) (phiAt G (fun v ↦ w (L v u)) i j) (X u)

variable {hG c w ℓ ρ χ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
  (hχ : ∀ e n, 0 ≤ χ e n) (hC : ContDiffOn ℝ 1 w (Ici c))

include hconn hw hc hχ hC

/-- Proposition 5.1(b). In the integrand `k` is the current vertex,
`z` is the local time vector and `r` is the vector of jump rates. -/
theorem phiDrift_eq_integral (i j : V) {t : ℝ} (ht : 0 ≤ t) :
    phiDrift hG c w ℓ ρ χ i j t =
      ∫ u in (0 : ℝ)..t,
        let k := X u
        let z := fun v ↦ L v u
        let r := fun v ↦ w (z v)
        ∑ h, r h / (∑ v, r v) ^ 2 *
          (2 * derivWithin w (Ici c) (z k) / (∑ v, r v) * kappaCurve G r w i j k h (z k) -
            derivWithin (kappaCurve G r w i j k h) (Ici c) (z k)) := by
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le ht]
  intro u hu
  exact phiPartial_eq_sum hconn hw hC i j (X u) (z := fun v ↦ L v u)
    (fun v ↦ (hc v).trans (localTime_mem_Icc hw hc hχ v hu.1).1)

variable (htend : Tendsto (fun n ↦ (skeleton hG w ℓ ρ χ n).time) atTop atTop)

include htend

/-- The time derivative of φ evaluated along the process is integrable
on every bounded interval. -/
theorem intervalIntegrable_phiPartial (i j : V) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun u ↦ phiPartial G c w i j (X u) (fun v ↦ L v u)) volume 0 t := by
  refine intervalIntegrable_position hw hc hχ htend ht
    (F := fun k u ↦ phiPartial G c w i j k (fun v ↦ L v u)) ?_
  intro k
  have hL : Continuous (fun u v ↦ L v u) :=
    continuous_pi fun v ↦ (lipschitzWith_localTime hw hc hχ v).continuous
  exact (continuousOn_phiPartial hconn hw hC i j k).comp hL.continuousOn
    (fun u hu v ↦ (hc v).trans (localTime_mem_Icc hw hc hχ v hu).1)

/-- Proposition 5.2. We keep the sign convention Rᵢ − Rⱼ of line 944. -/
theorem reciprocalTime_sub_eq (i j : V) {t : ℝ} (ht : 0 ≤ t) :
    reciprocalTime hG w ℓ ρ χ i t - reciprocalTime hG w ℓ ρ χ j t =
      phiAt G (fun v ↦ w (L v t)) i j (X t) - phiAt G (fun v ↦ w (ℓ v)) i j ρ -
        compensatedPhi hG c w ℓ ρ χ i j t - phiDrift hG c w ℓ ρ χ i j t := by
  let f (i : V) (u : ℝ) := if X u = i then (w (L i u))⁻¹ else 0
  let A (u : ℝ) := phiPartial G c w i j (X u) (fun v ↦ L v u)
  have hf : ContinuousOn (fun u ↦ (w u)⁻¹) (Ici c) :=
    hC.continuousOn.inv₀ fun x hx ↦ (hw x hx).ne'
  have hfi (k : V) : IntervalIntegrable (f k) volume 0 t :=
    intervalIntegrable_occupation hw hc hχ htend k ht hf
  have hA : IntervalIntegrable A volume 0 t :=
    intervalIntegrable_phiPartial hconn hw hc hχ hC htend i j ht
  have heq : (∫ u in (0 : ℝ)..t, A u +
        gen G (fun v ↦ w (L v u)) (phiAt G (fun v ↦ w (L v u)) i j) (X u)) =
      ∫ u in (0 : ℝ)..t, A u + (f i u - f j u) := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le ht]
    intro u hu
    let r := fun v ↦ w (L v u)
    have hr (v) : 0 < r v := hw _ ((hc v).trans (localTime_mem_Icc hw hc hχ v hu.1).1)
    have hφ : phiAt G r i j = phi hconn hr i j := funext (phiAt_eq_phi hconn hr i j)
    change A u + gen G r (phiAt G r i j) (X u) = _
    rw [hφ, gen_phi]
    simp only [f, r, ite_div, one_div, zero_div]
  rw [reciprocalTime_sub, compensatedPhi, phiDrift, heq, intervalIntegral.integral_add hA
    ((hfi i).sub (hfi j)), intervalIntegral.integral_sub (hfi i) (hfi j)]
  have hocc (k : V) : (∫ u in (0 : ℝ)..t, f k u) =
      ∫ v in ℓ k..L k t, (w v)⁻¹ := integral_occupation hw hc hχ htend k ht hf
  rw [hocc i, hocc j, sub_sub_cancel, add_sub_cancel_left]

end NonlinearVRJP
