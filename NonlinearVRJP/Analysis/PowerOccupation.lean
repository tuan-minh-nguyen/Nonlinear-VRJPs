/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.FluctuationRecovery
public import NonlinearVRJP.Poisson.Decomposition
import NonlinearVRJP.Localisation.Visits
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
# Reciprocal weights for rescaled local times

For `paper/main.tex`, lines 2251–2264, we express the fluctuation relative
to the initial vertex ρ in terms of the reciprocal weight integrals at
the original time nt. Using Proposition 5.2, we then separate the compensated
process from the drift and the two endpoint values of φ.
-/

public section

open SimpleGraph Filter Set

namespace NonlinearVRJP

open Poisson

private lemma fluctuationPhi_div {n x : ℝ} (hn : 0 < n) (hx : 0 < x) (α : ℝ) :
    fluctuationPhi α (x / n) = n ^ (α - 1) * fluctuationPhi α x := by
  unfold fluctuationPhi
  rw [Real.div_rpow hx.le hn.le, div_eq_mul_inv (x ^ (1 - α)),
    ← Real.rpow_neg hn.le, neg_sub]
  ring

private lemma integral_inv_rpow_eq {α a b : ℝ} (hα : 1 < α) (ha : 0 < a) (hab : a ≤ b) :
    (∫ u in a..b, (u ^ α)⁻¹) = fluctuationPhi α a - fluctuationPhi α b := by
  have hp (u : ℝ) (hu : u ∈ uIcc a b) : 0 < u :=
    ha.trans_le ((uIcc_of_le hab) ▸ hu : u ∈ Icc a b).1
  rw [← neg_sub_neg (fluctuationPhi α b) (fluctuationPhi α a)]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x ↦ -fluctuationPhi α x) ?_ ?_
  · intro u hu
    simpa only [Pi.neg_def, neg_neg, Real.rpow_neg (hp u hu).le] using
      (hasDerivAt_fluctuationPhi hα (hp u hu)).neg
  · apply ContinuousOn.intervalIntegrable
    intro u hu
    exact ((Real.continuousAt_rpow_const u α (Or.inl (hp u hu).ne')).inv₀
      (Real.rpow_pos_of_pos (hp u hu) _).ne').continuousWithinAt

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]

/-- The change of scale in lines 2251 and 2259. Here n is the time scale
and r is the prefactor of the difference of the values of Φ. -/
theorem fluctuationDifference_eq_reciprocalTime (g : ∀ v, (G.neighborSet v).Nonempty)
    {ϑ : V → ℝ} (hϑ : ∀ v, 0 < ϑ v) {α : ℝ} (hα : 1 < α) (ρ : V)
    {χ : G.Dart → ℕ → ℝ} (hχ : ∀ e k, 0 ≤ χ e k) {n : ℝ} (hn : 0 < n)
    (r : ℝ) (i : V) {t : ℝ} (ht : 0 ≤ t) :
    let w := fun x : ℝ ↦ x ^ α
    let ℓ := fun v ↦ n * ϑ v
    fluctuationDifference α r ρ (fun v ↦ localTime g w ℓ ρ χ v (n * t) / n) ϑ i =
      r * n ^ (α - 1) * (reciprocalTime g w ℓ ρ χ ρ (n * t) -
        reciprocalTime g w ℓ ρ χ i (n * t)) := by
  intro w ℓ
  let L := localTime g w ℓ ρ χ
  let : Nonempty V := ⟨ρ⟩
  obtain ⟨j, hj⟩ := Finite.exists_min ℓ
  have hℓ (v : V) : 0 < ℓ v := mul_pos hn (hϑ v)
  have hw (x : ℝ) (hx : ℓ j ≤ x) : 0 < w x := Real.rpow_pos_of_pos ((hℓ j).trans_le hx) _
  have hl (v : V) : ℓ v ≤ L v (n * t) := (localTime_mem_Icc hw hj hχ v (mul_nonneg hn.le ht)).1
  have hi (v : V) : fluctuationPhi α (ϑ v) = n ^ (α - 1) * fluctuationPhi α (ℓ v) := by
    rw [← fluctuationPhi_div hn (hℓ v)]
    exact congrArg (fluctuationPhi α) (mul_div_cancel_left₀ (ϑ v) hn.ne').symm
  rw [fluctuationDifference, reciprocalTime_sub, integral_inv_rpow_eq hα (hℓ ρ) (hl ρ),
    integral_inv_rpow_eq hα (hℓ i) (hl i),
    fluctuationPhi_div hn ((hℓ i).trans_le (hl i)),
    fluctuationPhi_div hn ((hℓ ρ).trans_le (hl ρ)), hi i, hi ρ]
  ring

variable [DecidableEq V] [DecidableRel G.Adj]

/-- The decomposition at time nt before estimating the error in line 2264.
We take c to be a positive lower bound on the original initial local times. -/
theorem fluctuationDifference_eq_compensatedPhi (hconn : G.Connected)
    (g : ∀ v, (G.neighborSet v).Nonempty) {ϑ : V → ℝ} {α : ℝ} (hα : 1 < α) (ρ : V)
    {χ : G.Dart → ℕ → ℝ} (hχ : ∀ e k, 0 ≤ χ e k)
    (hdiv : ∀ e, ¬ BddAbove (Set.range fun m ↦ ∑ k ∈ Finset.range m, χ e k))
    {n c : ℝ} (hn : 0 < n) (hc : 0 < c) (hmin : ∀ i, c ≤ n * ϑ i)
    (r : ℝ) (i : V) {t : ℝ} (ht : 0 ≤ t) :
    let w := fun x : ℝ ↦ x ^ α
    let ℓ := fun v ↦ n * ϑ v
    let L := localTime g w ℓ ρ χ
    let X := position g w ℓ ρ χ
    fluctuationDifference α r ρ (fun v ↦ L v (n * t) / n) ϑ i =
      r * n ^ (α - 1) * (compensatedPhi g c w ℓ ρ χ i ρ (n * t) +
        phiDrift g c w ℓ ρ χ i ρ (n * t) -
        phiAt G (fun v ↦ w (L v (n * t))) i ρ (X (n * t)) + phiAt G (fun v ↦ w (ℓ v)) i ρ ρ) := by
  intro w ℓ L X
  have hϑ (v : V) : 0 < ϑ v := pos_of_mul_pos_right (hc.trans_le (hmin v)) hn.le
  have hw (x : ℝ) (hx : c ≤ x) : 0 < w x := Real.rpow_pos_of_pos (hc.trans_le hx) _
  have hm : MonotoneOn w (Ici c) :=
    fun _ ha _ _ hab ↦ Real.rpow_le_rpow (hc.le.trans ha) hab (zero_le_one.trans hα.le)
  have hC : ContDiffOn ℝ 1 w (Ici c) :=
    contDiffOn_id.rpow_const_of_ne (fun _ hx ↦ (hc.trans_le hx).ne')
  have htop : Tendsto (fun k ↦ (skeleton g w ℓ ρ χ k).time) atTop atTop :=
    tendsto_skeleton_time_of_finite_range hw hm hmin hχ hdiv (Set.toFinite _)
  rw [fluctuationDifference_eq_reciprocalTime g hϑ hα ρ hχ hn r i ht,
    ← neg_sub (reciprocalTime g w ℓ ρ χ i (n * t)),
    reciprocalTime_sub_eq hconn hw hmin hχ hC htop i ρ (mul_nonneg hn.le ht)]
  ring

end NonlinearVRJP
