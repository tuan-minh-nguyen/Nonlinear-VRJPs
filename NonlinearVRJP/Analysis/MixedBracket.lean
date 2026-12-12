/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.Resistance
public import NonlinearVRJP.Poisson.PairValue

/-!
# The rate of quadratic covariation

In `paper/main.tex`, lines 2265–2269 and 2279–2286, we sum the product
of two increments of the Poisson solutions over the neighbours of the
current vertex k, with weights given by the jump rates. For the power
rates we identify its invariant average in terms of effective resistance.
-/

public section

noncomputable section

open Finset

namespace NonlinearVRJP

open Poisson

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The rate of quadratic covariation at vertex k in line 2283,
for the pair of martingales indexed by i and j with fixed vertex ρ. -/
@[expose] def mixedBracket (G : SimpleGraph V) [G.LocallyFinite] [DecidableRel G.Adj]
    (α : ℝ) (i j ρ k : V) (z : V → ℝ) : ℝ :=
  let r := fun v ↦ z v ^ α
  ∑ h ∈ G.neighborFinset k, r h * (phiAt G r i ρ h - phiAt G r i ρ k) *
    (phiAt G r j ρ h - phiAt G r j ρ k)

variable {G : SimpleGraph V} [G.LocallyFinite] [DecidableRel G.Adj]

/-- At each positive local time vector the rate in line 2283 is continuous. -/
theorem continuousAt_mixedBracket (hconn : G.Connected) (α : ℝ) (i j ρ k : V)
    (z : V → ℝ) (hz : ∀ v, 0 < z v) :
    ContinuousAt (mixedBracket G α i j ρ k) z := by
  let R (x : V → ℝ) (v : V) := x v ^ α
  have hR (v : V) : ContinuousAt (fun x ↦ R x v) z :=
    (continuous_apply v).continuousAt.rpow_const (Or.inl (hz v).ne')
  have hR' : ContinuousAt R z := continuousAt_pi.mpr hR
  have hp (v : V) : 0 < R z v := Real.rpow_pos_of_pos (hz v) α
  have hφ (a b : V) : ContinuousAt (fun x ↦ phiAt G (R x) a ρ b) z :=
    (contDiffAt_phiAt hconn hp a ρ b).continuousAt.comp hR'
  refine tendsto_finsetSum _ fun h _ ↦ ?_
  exact ((hR h).mul ((hφ i h).sub (hφ i k))).mul ((hφ j h).sub (hφ j k))

/-- For a single martingale the mixed rate agrees with the rate of its
quadratic variation. -/
theorem mixedBracket_self (G : SimpleGraph V) [G.LocallyFinite] [DecidableRel G.Adj]
    (α : ℝ) (i ρ k : V) (z : V → ℝ) :
    mixedBracket G α i i ρ k z = bracketAtVertex G (fun u ↦ u ^ α) i ρ k z := by
  simp only [mixedBracket, bracketAtVertex, sq, mul_assoc]

/-- We express twice the mixed rate as the sum of the two diagonal rates
minus the rate for the pair i,j, as in the polarization in line 2279. -/
theorem two_mul_mixedBracket (G : SimpleGraph V) [G.LocallyFinite] [DecidableRel G.Adj]
    (α : ℝ) (i j ρ k : V) (z : V → ℝ) :
    2 * mixedBracket G α i j ρ k z =
      bracketAtVertex G (fun u ↦ u ^ α) i ρ k z +
      bracketAtVertex G (fun u ↦ u ^ α) j ρ k z -
      bracketAtVertex G (fun u ↦ u ^ α) i j k z := by
  have he (r : V → ℝ) (a : V) :
      phiAt G r i j a = phiAt G r i ρ a - phiAt G r j ρ a := by
    unfold phiAt
    ring
  simp only [mixedBracket, bracketAtVertex, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun h _ ↦ ?_
  rw [he, he]
  ring

/-- The invariant average of the mixed rate is the integrand in line 2286. -/
theorem average_mixedBracket (hconn : G.Connected) (α : ℝ) (i j ρ : V)
    (z : V → ℝ) (hz : ∀ v, 0 < z v) :
    let R := effectiveResistance G (fun v ↦ z v ^ α)
    ∑ k, (z k ^ α / ∑ v, z v ^ α) * mixedBracket G α i j ρ k z =
      (R i ρ + R j ρ - R i j) / ∑ v, z v ^ α := by
  let r (v : V) := z v ^ α
  have hr (v : V) : 0 < r v := Real.rpow_pos_of_pos (hz v) α
  intro R
  rw [show R = effectiveResistance G r from rfl, ← average_bracket_eq_effectiveResistance hconn hr]
  simp only [mixedBracket, ← phiAt_eq_phi hconn hr, invariant, r]
  refine sum_congr rfl fun k _ ↦ ?_
  congr 2
  ext h
  simp

end NonlinearVRJP
