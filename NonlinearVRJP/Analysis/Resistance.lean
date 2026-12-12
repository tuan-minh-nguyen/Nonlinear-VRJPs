/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.PhiSmooth
public import NonlinearVRJP.Analysis.EqualInitial
import Mathlib.Algebra.BigOperators.Field

/-!
# Effective resistance and the covariance for equal initial local times

We work with the unit current equation in `paper/main.tex`, lines 2194–2198
and 2272–2286. We write r for the rates, so that the conductance between
adjacent vertices k and h is r k times r h. For a local time vector z we
take r k = (z k) ^ α. We prove the resistance scaling and evaluate the
integral in the covariance formula for equal initial local times
(lines 159–160, 173 and 2310–2318).
-/

@[expose] public section

noncomputable section

open Finset Set

namespace NonlinearVRJP

open Poisson

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (hconn : G.Connected) {r : V → ℝ} (hr : ∀ v, 0 < r v)

/-- Effective resistance for positive rates on a finite connected graph.
We compute the voltage difference from the two columns of the Poisson
solution. We include the case of coincident vertices, with resistance zero. -/
def effectiveResistance (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℝ) (i j : V) : ℝ :=
  phiAt G r i j j - phiAt G r i j i

theorem effectiveResistance_eq_potential_sub (i j : V) :
    effectiveResistance G r i j = potential hconn hr i j i - potential hconn hr i j j := by
  have hV := hconn.nonempty
  have hW : 0 < ∑ v, r v := sum_pos (fun v _ ↦ hr v) univ_nonempty
  rw [effectiveResistance, phiAt_eq_phi hconn hr, phiAt_eq_phi hconn hr, phi_sub_phi,
    kappa_eq_sum_mul_sub_potential, mul_div_cancel_left₀ _ hW.ne']

/-- The voltage for a unit current from i to j solves (gff:resistance). -/
theorem laplacian_potential (i j k : V) :
    ∑ h ∈ G.neighborFinset k, r k * r h *
      (potential hconn hr i j k - potential hconn hr i j h) =
        (if k = i then 1 else 0) - (if k = j then 1 else 0) := by
  rw [← neg_sub, ← weighted_gen_potential hconn hr i j k]
  simp only [gen, mul_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun h _ ↦ by ring

include hconn hr

/-- Every solution of the unit current equation has the same voltage
difference across the endpoints. We pin the difference of two solutions
at j and apply the maximum principle. -/
theorem effectiveResistance_eq_of_laplacian {i j : V} {u : V → ℝ}
    (hu : ∀ k, ∑ h ∈ G.neighborFinset k, r k * r h * (u k - u h) =
      (if k = i then 1 else 0) - (if k = j then 1 else 0)) :
    effectiveResistance G r i j = u i - u j := by
  let f := potential hconn hr i j
  let d := fun k ↦ (f k - f j) - (u k - u j)
  have hd : d = 0 := by
    apply eq_zero_of_gen_eq_zero hconn hr (j := j) (by simp [d])
    intro k _
    apply mul_left_cancel₀ (hr k).ne'
    rw [mul_zero]
    calc
      _ = (∑ h ∈ G.neighborFinset k, r k * r h * (u k - u h)) -
          ∑ h ∈ G.neighborFinset k, r k * r h * (f k - f h) := by
        rw [gen, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun h _ ↦ by dsimp only [d]; ring
      _ = 0 := by rw [hu, show f = potential hconn hr i j from rfl, laplacian_potential, sub_self]
  rw [effectiveResistance_eq_potential_sub hconn hr]
  exact sub_eq_zero.mp (congrFun hd i)

/-- Multiplying all rates by a positive constant a multiplies edge
conductances by a² and divides effective resistances by a². -/
theorem effectiveResistance_mul_rates {a : ℝ} (ha : 0 < a) (i j : V) :
    effectiveResistance G (fun v ↦ a * r v) i j =
      (a ^ 2)⁻¹ * effectiveResistance G r i j := by
  rw [effectiveResistance_eq_potential_sub hconn hr, mul_sub]
  refine effectiveResistance_eq_of_laplacian hconn (fun v ↦ mul_pos ha (hr v))
    (u := fun k ↦ (a ^ 2)⁻¹ * potential hconn hr i j k) (i := i) (j := j) ?_
  intro k
  rw [← laplacian_potential hconn hr i j k]
  refine sum_congr rfl fun h _ ↦ ?_
  field_simp

omit hr

/-- Equation (gff:resistance) for the constant local time profile x.
On the right we take unit conductances. -/
theorem effectiveResistance_const {x : ℝ} (hx : 0 < x) (α : ℝ) (i j : V) :
    effectiveResistance G (fun _ ↦ x ^ α) i j =
      x ^ (-2 * α) * effectiveResistance G (fun _ ↦ 1) i j := by
  have h := effectiveResistance_mul_rates hconn (r := fun _ ↦ 1) (fun _ ↦ one_pos)
    (Real.rpow_pos_of_pos hx α) i j
  simp only [mul_one] at h
  rw [h, neg_mul, Real.rpow_neg hx.le, mul_comm (2 : ℝ) α, Real.rpow_mul hx.le,
    Real.rpow_two]

/-- The resistance at time t along the ODE with equal initial values,
as in line 2316. -/
theorem effectiveResistance_eq_of_eq_const {θ α t : ℝ} (hθ : 0 < θ) (hα : 1 < α)
    {y : ℝ → V → ℝ} (hy₀ : y 0 = fun _ ↦ θ)
    (hy : ∀ s, 0 ≤ s → HasDerivWithinAt y
      (fun v ↦ y s v ^ α / ∑ u, y s u ^ α) (Ici 0) s)
    (ht : 0 ≤ t) (i j : V) :
    effectiveResistance G (fun v ↦ y t v ^ α) i j =
      (θ + t / Fintype.card V) ^ (-2 * α) * effectiveResistance G (fun _ ↦ 1) i j := by
  have hV := hconn.nonempty
  simp only [ode_eq_of_eq_const hθ hα hy₀ hy ht]
  exact effectiveResistance_const hconn (add_pos_of_pos_of_nonneg hθ
    (div_nonneg ht (Nat.cast_nonneg _))) α i j

/-- For equal initial values we evaluate the covariance integral of
line 160. The last factor is the covariance of the pinned field with
unit conductances, as in line 173. -/
theorem integral_effectiveResistance_eq_of_eq_const {θ α s t : ℝ}
    (hθ : 0 < θ) (hα : 1 < α) {y : ℝ → V → ℝ} (hy₀ : y 0 = fun _ ↦ θ)
    (hy : ∀ u, 0 ≤ u → HasDerivWithinAt y
      (fun v ↦ y u v ^ α / ∑ w, y u w ^ α) (Ici 0) u)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (i j ρ : V) :
    let R := fun u ↦ effectiveResistance G (fun v ↦ y u v ^ α)
    let R₁ := effectiveResistance G (fun _ ↦ 1)
    (∫ u in (0 : ℝ)..min s t,
      (R u i ρ + R u j ρ - R u i j) / (∑ v, y u v ^ α)) =
      2 / (3 * α - 1) * (θ ^ (1 - 3 * α) -
        (θ + min s t / Fintype.card V) ^ (1 - 3 * α)) *
        ((R₁ i ρ + R₁ j ρ - R₁ i j) / 2) := by
  intro R R₁
  have hV := hconn.nonempty
  have hN : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← integral_rescaled_covariance hθ hα hN hs ht]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le (le_min hs ht)] at hu
  have hR := effectiveResistance_eq_of_eq_const hconn hθ hα hy₀ hy hu.1
  have hsum : ∑ v, y u v ^ α = Fintype.card V * (θ + u / Fintype.card V) ^ α := by
    simp only [ode_eq_of_eq_const hθ hα hy₀ hy hu.1, sum_const, card_univ, nsmul_eq_mul]
  dsimp only [R, R₁]
  rw [hR, hR, hR, hsum, mul_sub, mul_add]

include hr

private lemma sum_invariant_mul_gen_phi (i j : V) (f : V → ℝ) :
    ∑ k, invariant r k * (f k * gen G r (phi hconn hr i j) k) =
      (f i - f j) / ∑ v, r v := by
  have aux (k v : V) :
      invariant r k * (f k * ((if k = v then 1 else 0) / r v)) =
        (if k = v then f k else 0) / ∑ w, r w := by
    by_cases h : k = v
    · subst v
      simp only [ite_true, invariant]
      have hp := hr k
      field_simp
    · simp [h]
  simp only [gen_phi, mul_sub, aux, sum_sub_distrib, ← sum_div, sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sub_div]

/-- The invariant average of the integrand of the quadratic covariation
of the martingales at vertices i and j, as in lines 2268 and 2279–2281. We apply the
generator to the product of the two Poisson solutions. -/
theorem average_bracket_eq_effectiveResistance (i j ρ : V) :
    let f := phi hconn hr i ρ
    let g := phi hconn hr j ρ
    ∑ k, invariant r k * ∑ h ∈ G.neighborFinset k,
      r h * (f h - f k) * (g h - g k) =
        (effectiveResistance G r i ρ + effectiveResistance G r j ρ -
          effectiveResistance G r i j) / ∑ v, r v := by
  intro f g
  have hprod (k : V) :
      ∑ h ∈ G.neighborFinset k, r h * (f h - f k) * (g h - g k) =
        gen G r (f * g) k - f k * gen G r g k - g k * gen G r f k := by
    simp only [gen, Pi.mul_apply, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun h _ ↦ by ring
  simp only [hprod]
  simp only [mul_sub, sum_sub_distrib, sum_invariant_mul_gen]
  rw [sum_invariant_mul_gen_phi hconn hr j ρ f, sum_invariant_mul_gen_phi hconn hr i ρ g]
  simp only [effectiveResistance, phiAt_eq_phi hconn hr, f, g, phi]
  ring

end NonlinearVRJP
