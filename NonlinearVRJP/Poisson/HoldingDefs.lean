/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.CompactBounds
public import NonlinearVRJP.Poisson.BracketProcess

/-!
# The compensated process and the square with its compensator

For Proposition 5.1(a) (`paper/main.tex`, lines 874–888 and 897–924)
we treat the two processes together. The parameter sq selects the square
minus the integral of Λ when true, and the compensated process when false.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace NonlinearVRJP

open Poisson

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [G.LocallyFinite] [DecidableRel G.Adj]
  (hG : ∀ v, (G.neighborSet v).Nonempty) (c : ℝ) (w : ℝ → ℝ) (ℓ : V → ℝ)
  (ρ : V) (χ : G.Dart → ℕ → ℝ)

local notation "X" => position hG w ℓ ρ χ
local notation "L" => localTime hG w ℓ ρ χ
local notation "M" => compensatedPhi hG c w ℓ ρ χ

/-- The two processes in the martingale assertions. -/
def pairProcess (i j : V) (sq : Bool) (t : ℝ) : ℝ :=
  if sq then M i j t ^ 2 - (∫ u in (0 : ℝ)..t, bracketIntegrand hG w ℓ ρ χ i j u)
  else M i j t

/-- The increment at a jump from k to a at time u. Both local times and
compensating integrals are evaluated at u. -/
def pairJump (i j : V) (sq : Bool) (k a : V) (u : ℝ) : ℝ :=
  let base := phiAt G (fun v ↦ w (L v u)) i j k - phiAt G (fun v ↦ w (ℓ v)) i j ρ -
    (∫ s in (0 : ℝ)..u, phiGenerator G c w i j (X s) (fun v ↦ L v s))
  let δ := phiAt G (fun v ↦ w (L v u)) i j a - phiAt G (fun v ↦ w (L v u)) i j k
  if sq then 2 * base * δ + δ ^ 2 else δ

end NonlinearVRJP
