/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tightness on the space of continuous paths

For Theorem 1.3 (`paper/main.tex`, lines 2289–2292), we pass from probability
estimates on the maximum and the modulus of continuity to tightness. We
choose a common bound and a countable family of oscillation estimates.
Using the Arzelà–Ascoli theorem, we prove compactness of the set of paths
satisfying all of these estimates.
-/

public section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace NonlinearVRJP

variable {I E : Type*} [MetricSpace I] [NormedAddCommGroup E] [ProperSpace E]

private lemma isCompact_bounded_modulus (B : ℝ) {d : ℕ → ℝ} (hd : ∀ k, 0 < d k) :
    IsCompact {f : C(I, E) | (∀ t, ‖f t‖ ≤ B) ∧
      ∀ k s t, dist s t ≤ d k → ‖f t - f s‖ ≤ 1 / ((k : ℝ) + 1)} := by
  let S := {f : I → E | (∀ t, ‖f t‖ ≤ B) ∧
    ∀ k s t, dist s t ≤ d k → ‖f t - f s‖ ≤ 1 / ((k : ℝ) + 1)}
  have he : Equicontinuous (fun f : S ↦ f.val) := by
    apply UniformEquicontinuous.equicontinuous
    refine Metric.uniformEquicontinuous_iff.mpr fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨d k, hd k, fun s t hst f ↦ ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact (f.property.2 k s t hst.le).trans_lt hk
  have hc : IsCompact S := by
    have hb : IsCompact {f : I → E | ∀ t, ‖f t‖ ≤ B} := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        (isCompact_pi_infinite (s := fun _ : I ↦ Metric.closedBall (0 : E) B)
          (fun _ ↦ isCompact_closedBall _ _))
    have hm : IsClosed {f : I → E | ∀ k s t, dist s t ≤ d k →
        ‖f t - f s‖ ≤ 1 / ((k : ℝ) + 1)} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun _ ↦ isClosed_iInter fun s ↦ isClosed_iInter fun t ↦
        isClosed_iInter fun _ ↦ isClosed_le
          (((continuous_apply t).sub (continuous_apply s)).norm) continuous_const
    exact hb.inter_right hm
  let K := {f : C(I, E) | f.toFun ∈ S}
  have hK : ContinuousMap.toFun '' K = S := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨f, hf, rfl⟩
      exact hf
    · intro f hf
      exact ⟨⟨f, he.continuous ⟨f, hf⟩⟩, hf, rfl⟩
  exact ArzelaAscoli.isCompact_of_equicontinuous K (hK.symm ▸ hc)
    (he.comp fun f : K ↦ ⟨f.val.toFun, f.property⟩)

/-- We require uniform bounds in probability for the supremum norm and
uniform control of the modulus of continuity at each positive tolerance. -/
theorem isTightMeasureSet_continuousMap_of_modulus (μ : ℕ → Measure C(I, E))
    [∀ n, IsProbabilityMeasure (μ n)]
    (hb : ∀ η > (0 : ℝ), ∃ B : ℝ, ∀ n, (μ n).real {f | ∃ t, B < ‖f t‖} ≤ η)
    (hm : ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∃ d > (0 : ℝ), ∀ n,
      (μ n).real {f | ∃ s t, dist s t ≤ d ∧ ε < ‖f t - f s‖} ≤ η) :
    IsTightMeasureSet (Set.range μ) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε ↦ ?_
  obtain ⟨p, hp, hsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  obtain ⟨B, hB⟩ := hb _ (NNReal.coe_pos.mpr (hp 0))
  choose d hd hmod using fun k : ℕ ↦
    hm (1 / ((k : ℝ) + 1)) (by positivity) _ (NNReal.coe_pos.mpr (hp (k + 1)))
  let bad : ℕ → Set C(I, E)
    | 0 => {f | ∃ t, B < ‖f t‖}
    | k + 1 => {f | ∃ s t, dist s t ≤ d k ∧ 1 / ((k : ℝ) + 1) < ‖f t - f s‖}
  refine ⟨_, isCompact_bounded_modulus B hd, ?_⟩
  rintro _ ⟨n, rfl⟩
  refine (measure_mono (t := ⋃ k, bad k) ?_).trans ((measure_iUnion_le bad).trans
    ((tsum_le_tsum ?_).trans hsum.le))
  · intro f hf
    by_contra he
    refine hf ⟨fun t ↦ le_of_not_gt fun h ↦ he (mem_iUnion.mpr ⟨0, t, h⟩),
      fun k s t hst ↦ le_of_not_gt fun h ↦ he (mem_iUnion.mpr ⟨k + 1, s, t, hst, h⟩)⟩
  · intro k
    dsimp only
    rw [← ofReal_measureReal (measure_ne_top (μ n) (bad k)), ENNReal.coe_nnreal_eq]
    apply ENNReal.ofReal_le_ofReal
    cases k with
    | zero => exact hB n
    | succ k => exact hmod k n

end NonlinearVRJP
