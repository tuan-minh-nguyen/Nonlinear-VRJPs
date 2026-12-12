/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.HoldingDefs
public import NonlinearVRJP.Localisation.Visits
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Paths of the integrated bracket rate

For Proposition 5.1(a) (`paper/main.tex`, lines 882–888), we integrate the
nonnegative rate Λ on each bounded interval. Almost surely the resulting
path starts at zero, is continuous and is nondecreasing.
-/

public section

open Filter Topology MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped NNReal

namespace NonlinearVRJP

variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
  {G : SimpleGraph V} [G.LocallyFinite] [DecidableRel G.Adj]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c))
  (hc : ∀ v, c ≤ ℓ v) (hC : ContDiffOn ℝ 1 w (Ici c))
  (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "Y" => (fun ω e k ↦ χ e k ω)

include hw hm hc hC hind hlaw

/-- We take the same event of probability one for the entire path. -/
theorem ae_bracket_paths (i j : V) :
    let A := fun (t : ℝ≥0) (ω : Ω) ↦
      ∫ u in (0 : ℝ)..(t : ℝ), bracketIntegrand g w ℓ ρ (Y ω) i j u
    ∀ᵐ ω ∂P, (A 0 ω = 0) ∧ Continuous (fun t ↦ A t ω) ∧ Monotone (fun t ↦ A t ω) := by
  intro A
  filter_upwards [ae_clock_regular hconn P χ hind hlaw,
    ae_tendsto_skeleton_time_of_finite hconn hw hm hc ρ P χ hind hlaw] with ω hω hd
  let f := bracketIntegrand g w ℓ ρ (Y ω) i j
  have hf {t : ℝ} (ht : 0 ≤ t) : IntervalIntegrable f volume 0 t :=
    intervalIntegrable_bracketIntegrand hconn hw hc hω.1 hC hd i j ht
  refine ⟨by simp [A], ?_, ?_⟩
  · have h : ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t, f u) (Ici 0) := by
      intro s hs
      obtain ⟨t, ht⟩ := exists_gt s
      have hh := intervalIntegral.continuousOn_primitive_interval'
        (hf (le_trans hs ht.le)) left_mem_uIcc
      rw [uIcc_of_le (le_trans hs ht.le)] at hh
      exact (hh s ⟨hs, ht.le⟩).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin (Ici 0) (Iic_mem_nhds ht))
    exact h.comp_continuous NNReal.continuous_coe (fun s ↦ s.property)
  intro s t hst
  change (∫ u in (0 : ℝ)..(s : ℝ), f u) ≤ ∫ u in (0 : ℝ)..(t : ℝ), f u
  refine le_trans ?_ (intervalIntegral.integral_add_adjacent_intervals (hf s.property)
    ((hf s.property).symm.trans (hf t.property))).le
  refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg (show (s : ℝ) ≤ t from hst)
    fun u hu ↦ ?_)
  have hu₀ := s.property.trans hu.1
  exact Finset.sum_nonneg fun a _ ↦ mul_nonneg
    (hw _ ((hc a).trans (localTime_mem_Icc hw hc hω.1 a hu₀).1)).le (sq_nonneg _)

end NonlinearVRJP
