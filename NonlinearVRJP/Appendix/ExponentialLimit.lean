/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Passage to the limit in an exponential moment

For Lemma B.3 of `paper/main.tex`, lines 2395–2429, we consider increasing
partial sums S starting from zero and converging almost surely to Z.
We first prove finiteness of the exponential moment by Fatou's lemma.
We then apply dominated convergence for both signs of the exponent y.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace NonlinearVRJP

/-- Suppose the expectations of exp(y Sₙ) Fₙ all equal C, where a ≤ Fₙ ≤ d
for deterministic constants 0 < a ≤ d and Fₙ tends almost surely to one.
We prove that the expectation of exp(y Z) equals C. -/
theorem lintegral_exp_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S F : ℕ → Ω → ℝ} {Z : Ω → ℝ} {a d y C : ℝ}
    (ha : 0 < a) (hS : ∀ n, AEMeasurable (S n) P) (hF : ∀ n, AEMeasurable (F n) P)
    (hm : ∀ᵐ ω ∂P, Monotone (fun n ↦ S n ω) ∧ S 0 ω = 0)
    (hs : ∀ᵐ ω ∂P, Tendsto (fun n ↦ S n ω) atTop (𝓝 (Z ω)))
    (hb : ∀ᵐ ω ∂P, ∀ n, a ≤ F n ω ∧ F n ω ≤ d)
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n ↦ F n ω) atTop (𝓝 1))
    (he : ∀ n, (∫⁻ ω, ENNReal.ofReal (Real.exp (y * S n ω) * F n ω) ∂P) = ENNReal.ofReal C)
    (hc : 0 < C) :
    (∫ ω, Real.exp (y * Z ω) ∂P) = C := by
  let U := fun n ω ↦ ENNReal.ofReal (Real.exp (y * S n ω) * F n ω)
  let V := fun ω ↦ ENNReal.ofReal (Real.exp (y * Z ω))
  have hU : ∀ n, AEMeasurable (U n) P := fun n ↦
    (((hS n).const_mul y).exp.mul (hF n)).ennreal_ofReal
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ U n ω) atTop (𝓝 (V ω)) := by
    filter_upwards [hs, ht] with ω h₁ h₂
    have h := ((h₁.const_mul y).rexp.mul h₂)
    rw [mul_one] at h
    exact ENNReal.tendsto_ofReal h
  have hconst : Tendsto (fun n ↦ ∫⁻ ω, U n ω ∂P) atTop (𝓝 (ENNReal.ofReal C)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (he n).symm)
  have hfin : (∫⁻ ω, V ω ∂P) < ∞ := by
    calc
      _ = ∫⁻ ω, liminf (fun n ↦ U n ω) atTop ∂P :=
        lintegral_congr_ae (hlim.mono fun _ h ↦ h.liminf_eq.symm)
      _ ≤ liminf (fun n ↦ ∫⁻ ω, U n ω ∂P) atTop := lintegral_liminf_le' hU
      _ = ENNReal.ofReal C := hconst.liminf_eq
      _ < ∞ := ENNReal.ofReal_lt_top
  let D := fun ω ↦ (V ω + 1) * ENNReal.ofReal d
  have hD : (∫⁻ ω, D ω ∂P) ≠ ∞ := by
    dsimp only [D]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_right' _ aemeasurable_const, lintegral_const, measure_univ, mul_one]
    exact (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨hfin, ENNReal.one_lt_top⟩)
      ENNReal.ofReal_lt_top).ne
  have hdom : ∀ n, U n ≤ᵐ[P] D := by
    intro n
    filter_upwards [hm, hs, hb] with ω hm' hs' hb'
    have hpos : 0 ≤ S n ω := hm'.2 ▸ hm'.1 (Nat.zero_le n)
    have hu : Real.exp (y * S n ω) ≤ Real.exp (y * Z ω) + 1 := by
      rcases le_total 0 y with hy | hy
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (hm'.1.ge_of_tendsto hs' n) hy)).trans (le_add_of_nonneg_right zero_le_one)
      · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hy hpos)).trans
          (le_add_of_nonneg_left (Real.exp_nonneg _))
    have hv := add_nonneg (Real.exp_nonneg (y * Z ω)) zero_le_one
    have h := mul_le_mul hu (hb' n).2 (ha.le.trans (hb' n).1) hv
    simpa only [ENNReal.ofReal_mul hv, ENNReal.ofReal_add (Real.exp_nonneg _) zero_le_one,
      ENNReal.ofReal_one, U, D, V] using ENNReal.ofReal_le_ofReal h
  have heq : (∫⁻ ω, V ω ∂P) = ENNReal.ofReal C :=
    tendsto_nhds_unique (tendsto_lintegral_of_dominated_convergence' D hU hdom hD hlim) hconst
  have hZ := aemeasurable_of_tendsto_metrizable_ae atTop hS hs
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
    (hZ.const_mul y).exp.aestronglyMeasurable]
  exact (congrArg ENNReal.toReal heq).trans (ENNReal.toReal_ofReal hc.le)

end NonlinearVRJP
