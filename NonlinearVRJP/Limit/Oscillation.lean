/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.BracketMaximal
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# A fourth moment bound for the oscillation of a martingale

For tightness in Theorem 1.3 (`paper/main.tex`, lines 2286–2292), we estimate
the probability of a large increment anywhere in a closed time interval.
Using conditional Jensen's inequality, we reduce the estimate to the first
crossing bound for a nonnegative martingale.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal

namespace NonlinearVRJP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0} {C ε : ℝ}

/-- We bound the crossing probability for increments from time s in terms of the
fourth moment of the increment from s to t. -/
theorem measureReal_exists_lt_abs_sub_pow_four (hM : Martingale M ℱ P)
    (hcad : ∀ᵐ ω ∂P, IsCadlag (fun u ↦ M u ω)) (hst : s ≤ t)
    (hb : ∀ u ∈ Icc s t, ∀ᵐ ω ∂P, |M u ω| ≤ C) (hε : 0 < ε) :
    P.real {ω | ∃ u ∈ Icc s t, ε < |M u ω - M s ω|} * ε ^ 4 ≤
      ∫ ω, (M t ω - M s ω) ^ 4 ∂P := by
  let X := fun u ↦ M u - M s
  let φ := fun x : ℝ ↦ x ^ 4
  have h4 : Even (4 : ℕ) := ⟨2, rfl⟩
  have hi : Integrable (X t) P := (hM.integrable t).sub (hM.integrable s)
  have hi4 : Integrable (φ ∘ X t) P := by
    refine Integrable.of_bound (hi.aestronglyMeasurable.pow 4) ((C + C) ^ 4) ?_
    filter_upwards [hb s (left_mem_Icc.mpr hst), hb t (right_mem_Icc.mpr hst)] with ω hs ht
    change ‖(M t ω - M s ω) ^ 4‖ ≤ (C + C) ^ 4
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add ht hs)) _
  have hX (u : ℝ≥0) (hu : u ∈ Icc s t) : StronglyMeasurable[ℱ u] (X u) :=
    (hM.stronglyMeasurable u).sub ((hM.stronglyMeasurable s).mono (ℱ.mono hu.1))
  have hp : ∀ᵐ ω ∂P, IsCadlag (fun u ↦ X u ω) :=
    hcad.mono fun _ h ↦ h.sub IsCadlag.const
  have hcross (u : ℝ≥0) (hu : u ∈ Icc s t) :
      ∀ᵐ ω ∂P, ε < |X u ω| → ε ^ 4 ≤ P[φ ∘ X t | ℱ u] ω := by
    have he : P[X t | ℱ u] =ᵐ[P] X u := by
      rw [show X t = M t - M s from rfl]
      refine (condExp_sub (hM.integrable t) (hM.integrable s) (ℱ u)).trans ?_
      rw [condExp_of_stronglyMeasurable (ℱ.le u)
        ((hM.stronglyMeasurable s).mono (ℱ.mono hu.1)) (hM.integrable s)]
      exact (hM.condExp_ae_eq hu.2).sub EventuallyEq.rfl
    have hj := h4.convexOn_pow.map_condExp_le_of_finiteDimensional (ℱ.le u) hi hi4
    filter_upwards [he, hj] with ω hw hx
    intro hω
    refine (pow_le_pow_left₀ hε.le hω.le 4).trans ?_
    rw [h4.pow_abs, ← hw]
    exact hx
  have hn : 0 ≤ᵐ[P] φ ∘ X t := Eventually.of_forall fun ω ↦ h4.pow_nonneg _
  have h := measureReal_exists_lt_abs_of_martingale hst hp hX
    (martingale_condExp (φ ∘ X t) ℱ P) (pow_pos hε 4) hcross (condExp_nonneg hn)
  rw [integral_condExp (ℱ.le t)] at h
  exact (le_div_iff₀ (pow_pos hε 4)).mp h

end NonlinearVRJP
