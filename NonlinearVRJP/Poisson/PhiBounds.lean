/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.Phi
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Order.Field

/-!
# Bounds on φ and convergence to zero

For Propositions 5.5 and 5.7 (paper/main.tex, lines 1087–1094 and
1415–1421), we average the increments of φ against the invariant law.
We bound the absolute value of φ uniformly in the current vertex and
prove convergence to zero when the rates at both endpoints diverge.
-/

public section

open Finset Filter Topology

namespace NonlinearVRJP.Poisson

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (hconn : G.Connected) {i j : V} {b : ℝ}

section

variable {r : V → ℝ} (hr : ∀ v, 0 < r v)

local notation "φ" => phi hconn hr
local notation "u" => potential hconn hr

/-- We bound φ by the difference between the maximum and the minimum of
the potential, using the vanishing mean of φ. -/
theorem abs_phi_le_potential_sub (i j k : V) :
    |φ i j k| ≤ u i j i - u i j j := by
  have := hconn.nonempty
  have hw : 0 < ∑ v, r v := sum_pos (fun v _ ↦ hr v) univ_nonempty
  calc
    _ = |∑ h, invariant r h * (φ i j k - φ i j h)| := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_invariant_mul_phi,
        sum_invariant r hr, one_mul, sub_zero]
    _ ≤ ∑ h, |invariant r h * (φ i j k - φ i j h)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ h, invariant r h * (u i j i - u i j j) := by
      refine sum_le_sum fun h _ ↦ ?_
      rw [abs_mul, abs_of_pos (invariant_pos r hr h), phi_sub_phi,
        kappa_eq_sum_mul_sub_potential, mul_div_cancel_left₀ _ hw.ne']
      exact mul_le_mul_of_nonneg_left (abs_sub_potential_le hconn hr i j h k)
        (invariant_pos r hr h).le
    _ = _ := by rw [← sum_mul, sum_invariant r hr, one_mul]

/-- The bound for adjacent endpoints in Proposition 5.5, with constant one. -/
theorem abs_phi_le_of_adj (hij : G.Adj i j) (k : V) :
    |φ i j k| ≤ 1 / (r i * r j) :=
  (abs_phi_le_potential_sub hconn hr i j k).trans (potential_sub_le_of_adj hconn hr hij)

/-- The bound at distance two for rates bounded below by b. -/
theorem abs_phi_le_of_dist_eq_two (hij : G.dist i j = 2)
    (hb : 0 < b) (hl : ∀ v, b ≤ r v) (k : V) :
    |φ i j k| ≤ 2 / (b * min (r i) (r j)) :=
  (abs_phi_le_potential_sub hconn hr i j k).trans
    (potential_sub_le_of_dist_eq_two hconn hr hij hb hl)

end

variable {T : Type*} {l : Filter T} {r : T → V → ℝ} (hr : ∀ t v, 0 < r t v)

/-- For adjacent endpoints the current vertex may vary arbitrarily with time. -/
theorem tendsto_phi_of_adj (hij : G.Adj i j)
    (hi : Tendsto (fun t ↦ r t i) l atTop) (hj : Tendsto (fun t ↦ r t j) l atTop)
    (X : T → V) : Tendsto (fun t ↦ phi hconn (hr t) i j (X t)) l (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (hi.atTop_mul_atTop₀ hj))
    (fun _ ↦ abs_nonneg _) (fun t ↦ abs_phi_le_of_adj hconn (hr t) hij (X t))

/-- At distance two we assume a fixed positive lower bound for all
rates, in addition to divergence of both endpoint rates. -/
theorem tendsto_phi_of_dist_eq_two (hij : G.dist i j = 2)
    (hb : 0 < b) (hl : ∀ t v, b ≤ r t v)
    (hi : Tendsto (fun t ↦ r t i) l atTop) (hj : Tendsto (fun t ↦ r t j) l atTop)
    (X : T → V) : Tendsto (fun t ↦ phi hconn (hr t) i j (X t)) l (𝓝 0) := by
  have hm : Tendsto (fun t ↦ min (r t i) (r t j)) l atTop := by
    refine tendsto_atTop.mpr fun B ↦ ?_
    filter_upwards [hi.eventually (eventually_ge_atTop B), hj.eventually (eventually_ge_atTop B)]
      with t hi' hj'
    exact le_min hi' hj'
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (hm.const_mul_atTop hb))
    (fun _ ↦ abs_nonneg _)
    (fun t ↦ abs_phi_le_of_dist_eq_two hconn (hr t) hij hb (hl t) (X t))

end NonlinearVRJP.Poisson
