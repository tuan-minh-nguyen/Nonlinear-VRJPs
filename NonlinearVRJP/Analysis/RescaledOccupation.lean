/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.Occupation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import NonlinearVRJP.Analysis.LocalTimeStability
import NonlinearVRJP.Localisation.Visits

/-!
# Occupation integrals for the rescaled walk

For the averaging argument in `paper/main.tex`, lines 153–156 and
2282–2286, we express each increment of the rescaled local time as
an integral of the indicator of the current vertex. We also prove
integrability after multiplication by a continuous function of the
positive local times.
-/

public section

open SimpleGraph Filter MeasureTheory Set

namespace NonlinearVRJP

variable {V : Type*} [DecidableEq V] [Fintype V] [Nontrivial V] {G : SimpleGraph V}
  [G.LocallyFinite]

/-- We observe the position at time n t and divide the local times by n.
The change of variables cancels the factor n in the occupation integral. -/
theorem rescaled_occupation (hconn : G.Connected) {ϑ : V → ℝ} (hϑ : ∀ v, 0 < ϑ v)
    {α : ℝ} (hα : 1 < α) (ρ : V) {χ : G.Dart → ℕ → ℝ} (hχ : ∀ e k, 0 ≤ χ e k)
    (hdiv : ∀ e, ¬ BddAbove (Set.range fun m ↦ ∑ k ∈ Finset.range m, χ e k))
    {n : ℝ} (hn : 0 < n) {T : ℝ} (hT : 0 < T) (i : V) {f : (V → ℝ) → ℝ}
    (hf : ∀ z, (∀ j, 0 < z j) → ContinuousAt f z) :
    let g := neighborSet_nonempty_of_connected hconn
    let x := fun t v ↦ localTime g (fun u ↦ u ^ α) (fun j ↦ n * ϑ j) ρ χ v (n * t) / n
    let b := fun t ↦ if position g (fun u ↦ u ^ α) (fun j ↦ n * ϑ j) ρ χ (n * t) = i
      then (1 : ℝ) else 0
    (∀ t ∈ Icc 0 T, x t i - x 0 i = ∫ s in (0 : ℝ)..t, b s) ∧
      IntervalIntegrable b volume 0 T ∧
      IntervalIntegrable (fun s ↦ b s * f (x s)) volume 0 T := by
  intro g x b
  let w (u : ℝ) := u ^ α
  let ℓ := fun j ↦ n * ϑ j
  let L := localTime g w ℓ ρ χ
  let B (s : ℝ) := if position g w ℓ ρ χ s = i then (1 : ℝ) else 0
  obtain ⟨j, hj⟩ := Finite.exists_min ℓ
  have hp : 0 < ℓ j := mul_pos hn (hϑ j)
  have hw (u : ℝ) (hu : ℓ j ≤ u) : 0 < w u := Real.rpow_pos_of_pos (hp.trans_le hu) _
  have hm : MonotoneOn w (Ici (ℓ j)) :=
    fun _ ha _ _ hab ↦ Real.rpow_le_rpow (hp.le.trans ha) hab (zero_le_one.trans hα.le)
  have hd := tendsto_skeleton_time_of_finite_range (hG := g) (ρ := ρ)
    hw hm hj hχ hdiv (Set.toFinite _)
  have hb : IntervalIntegrable b volume 0 T := by
    have hB : IntervalIntegrable B volume 0 (n * T) :=
      intervalIntegrable_occupation hw hj hχ hd i (mul_pos hn hT).le
        (continuousOn_const (c := (1 : ℝ)))
    simpa only [zero_div, mul_div_cancel_left₀ _ hn.ne'] using hB.comp_mul_left (c := n)
  refine ⟨?_, hb, hb.mul_continuousOn ?_⟩
  · intro t ht
    have h₀ : L i 0 = ℓ i := localTime_skeleton_time hw hj hχ 0 i
    have h := integral_occupation hw hj hχ hd i (mul_nonneg hn.le ht.1)
      (continuousOn_const (c := (1 : ℝ)))
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
    change L i (n * t) / n - L i (n * 0) / n = ∫ s in (0 : ℝ)..t, B (n * s)
    rw [intervalIntegral.integral_comp_mul_left B hn.ne', mul_zero, h₀, smul_eq_mul, ← sub_div,
      div_eq_inv_mul]
    exact congrArg (n⁻¹ * ·) h.symm
  · obtain ⟨hx, hbox⟩ := continuous_rescaled_localTime g hϑ α ρ hn hχ
    rw [uIcc_of_le hT.le]
    intro s hs
    exact ((hf (x s) (fun v ↦ (hϑ v).trans_le (hbox s hs.1 v).1)).comp
      hx.continuousAt).continuousWithinAt

end NonlinearVRJP
