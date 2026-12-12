/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# A bound on the sum of reciprocal weights

Source: `paper/main.tex`, lines 425–426, 451–466 and 2395–2411.

For the returns to the initial vertex, we consider a lower bound `c + (k/2 + K)/D`
on its local time at the successive departures. By the integral test applied to
`x ↦ 1 / w (c + x/(2D))`, we can make the sum of the corresponding reciprocal
weights arbitrarily small by increasing `K`.
-/

public section

open Filter MeasureTheory Set

namespace NonlinearVRJP

/-- We sum the reciprocal weights at equally spaced points of `[c, ∞)`. -/
theorem summable_inv_weight {w : ℝ → ℝ} {c : ℝ} (hw : ∀ t, c ≤ t → 0 < w t)
    (hm : MonotoneOn w (Ici c)) (hint : IntegrableOn (fun t ↦ (w t)⁻¹) (Ici c))
    {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ ↦ (w (c + n * a))⁻¹) := by
  have ht : IntegrableOn (fun t ↦ (w (c + t))⁻¹) (Ioi 0) := by
    have h := ((measurePreserving_add_left volume c).integrableOn_comp_preimage
      (measurableEmbedding_addLeft c)).mpr hint
    exact h.mono_set fun t ht ↦ le_add_of_nonneg_right (le_of_lt ht)
  have hs : IntegrableOn (fun t ↦ (w (c + t * a))⁻¹) (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_right_iff (fun t ↦ (w (c + t))⁻¹) 0 ha).mpr
    rwa [zero_mul]
  have hc (x : ℝ) (hx : 0 ≤ x) : c ≤ c + x * a :=
    le_add_of_nonneg_right (mul_nonneg hx ha.le)
  have hanti : AntitoneOn (fun x ↦ (w (c + x * a))⁻¹) (Ici 0) := by
    intro x hx y hy hxy
    exact inv_anti₀ (hw _ (hc x hx)) (hm (hc x hx) (hc y hy)
      (add_le_add_right (mul_le_mul_of_nonneg_right hxy ha.le) c))
  exact hanti.summable_of_integrableOn_Ioi_zero hs fun t ht ↦
    (inv_pos.mpr (hw _ (hc t (le_of_lt ht)))).le

/-- For large `K`, the infinite sum starting at the point `c + K/D` is at most `ε`. -/
theorem eventually_trap_tsum_le {w : ℝ → ℝ} {c : ℝ} (hw : ∀ t, c ≤ t → 0 < w t)
    (hm : MonotoneOn w (Ici c)) (hint : IntegrableOn (fun t ↦ (w t)⁻¹) (Ici c))
    {D : ℝ} (hD : 0 < D) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop,
      Summable (fun k : ℕ ↦ (w (c + ((k : ℝ) / 2 + K) / D))⁻¹) ∧
        (∑' k : ℕ, (w (c + ((k : ℝ) / 2 + K) / D))⁻¹) ≤ ε := by
  let f (n : ℕ) := (w (c + n * (2 * D)⁻¹))⁻¹
  have hs : Summable f := summable_inv_weight hw hm hint (by positivity)
  have hK : Tendsto (fun K : ℕ ↦ 2 * K) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun K ↦ by change K ≤ 2 * K; omega) tendsto_id
  filter_upwards [((tendsto_sum_nat_add f).comp hK).eventually_le_const hε] with K h
  have heq : (fun k : ℕ ↦ (w (c + ((k : ℝ) / 2 + K) / D))⁻¹) =
      fun k ↦ f (k + 2 * K) := by
    funext k
    have heq' : ((k : ℝ) / 2 + K) / D = (↑(k + 2 * K) : ℝ) * (2 * D)⁻¹ := by
      push_cast
      field_simp
    rw [heq']
  rw [heq]
  exact ⟨(summable_nat_add_iff _).mpr hs, h⟩

/-- The same bound holds simultaneously for all finite partial sums. -/
theorem tendsto_trap_sum {w : ℝ → ℝ} {c : ℝ} (hw : ∀ t, c ≤ t → 0 < w t)
    (hm : MonotoneOn w (Ici c)) (hint : IntegrableOn (fun t ↦ (w t)⁻¹) (Ici c))
    {D : ℝ} (hD : 0 < D) :
    ∀ ε > (0 : ℝ), ∀ᶠ K : ℕ in atTop, ∀ m : ℕ,
      (∑ k ∈ Finset.range m, (w (c + ((k : ℝ) / 2 + K) / D))⁻¹) ≤ ε := by
  intro ε hε
  filter_upwards [eventually_trap_tsum_le hw hm hint hD ε hε] with K hK
  intro m
  refine (hK.1.sum_le_tsum _ fun k _ ↦ ?_).trans hK.2
  exact (inv_pos.mpr (hw _ (le_add_of_nonneg_right (by positivity)))).le

end NonlinearVRJP
