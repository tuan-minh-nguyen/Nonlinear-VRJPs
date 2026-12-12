/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.ConditionalBounds
public import NonlinearVRJP.Construction.RateLimit
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Versions of the conditional probabilities

In Proposition 2.1 (`paper/main.tex`, lines 99–106 and 296–310), a bound
for each fixed h may have an exceptional set depending on h. For 0 ≤ h ≤ 1
we replace each value outside the bounds by the nearer endpoint. For
each fixed h this changes the conditional probability only on a null set.
We then take the right limit over all real h on one event of probability one.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace NonlinearVRJP

variable {Ω : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
  {q : ℝ → Ω → ℝ} {M : ℝ}

private theorem exists_version_of_limit {f : ℝ → Ω → ℝ≥0∞} {W : Ω → ℝ}
    (hq : ∀ h, Measurable[m] (q h)) (hf : ∀ h, Measurable[m] (f h))
    (he : ∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∀ᵐ ω ∂P, (f h ω).toReal = q h ω)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun h ↦ (f h ω).toReal / h) (𝓝[>] 0) (𝓝 (W ω))) :
    ∃ Q : ℝ → Ω → ℝ, (∀ h, Measurable[m] (Q h)) ∧ (∀ h, Q h =ᵐ[P] q h) ∧
      ∀ᵐ ω ∂P, Tendsto (fun h ↦ Q h ω / h) (𝓝[>] 0) (𝓝 (W ω)) := by
  let Q := fun h ω ↦ if 0 ≤ h ∧ h ≤ 1 then (f h ω).toReal else q h ω
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro h
    by_cases hh : 0 ≤ h ∧ h ≤ 1
    · simp only [Q, ite_eq_left hh]
      exact (hf h).ennreal_toReal
    · simp only [Q, ite_eq_right hh]
      exact hq h
  · intro h
    by_cases hh : 0 ≤ h ∧ h ≤ 1
    · filter_upwards [he h hh.1 hh.2] with ω hω
      exact (ite_eq_left hh).trans hω
    · exact Eventually.of_forall fun _ ↦ ite_eq_right hh
  · filter_upwards [hl] with ω hω
    refine hω.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))] with h hh h1
    exact congrArg (· / h) (ite_eq_left (show 0 ≤ h ∧ h ≤ 1 from ⟨le_of_lt hh, le_of_lt h1⟩)).symm

/-- We choose versions of the conditional probabilities of one specified
jump with almost sure first-order coefficient W. We use |M| in the
lower estimate so the two endpoints are ordered for all h ≥ 0. -/
theorem exists_measurable_rate_version {W : Ω → ℝ}
    (hq : ∀ h, Measurable[m] (q h)) (hw : AEStronglyMeasurable[m] W P) (hp : 0 ≤ᵐ[P] W)
    (hb : ∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∀ᵐ ω ∂P,
      max (h * (1 - 2 * M * h)) 0 * W ω ≤ q h ω ∧ q h ω ≤ max h 0 * W ω) :
    ∃ Q : ℝ → Ω → ℝ, (∀ h, Measurable[m] (Q h)) ∧ (∀ h, Q h =ᵐ[P] q h) ∧
      ∀ᵐ ω ∂P, Tendsto (fun h ↦ Q h ω / h) (𝓝[>] 0) (𝓝 (W ω)) := by
  let Z := hw.mk W
  have hz : Measurable[m] Z := hw.stronglyMeasurable_mk.measurable
  let L := fun h ω ↦ ENNReal.ofReal (h * (1 - 2 * |M| * h)) * ENNReal.ofReal (Z ω)
  let U := fun h ω ↦ ENNReal.ofReal h * ENNReal.ofReal (Z ω)
  let f := fun h ω ↦ max (L h ω) (min (U h ω) (ENNReal.ofReal (q h ω)))
  have hf (h : ℝ) : Measurable[m] (f h) :=
    (measurable_const.mul hz.ennreal_ofReal).max
      ((measurable_const.mul hz.ennreal_ofReal).min (hq h).ennreal_ofReal)
  refine exists_version_of_limit (f := f) hq hf ?_ ?_
  · intro h ht h1
    filter_upwards [hp, hb h ht h1, hw.ae_eq_mk] with ω hω hq he
    change W ω = Z ω at he
    change 0 ≤ W ω at hω
    have hpos := (mul_nonneg (le_max_right _ 0) hω).trans hq.1
    have hL : L h ω ≤ ENNReal.ofReal (q h ω) := by
      unfold L
      rw [← he, ← ENNReal.ofReal_mul' hω]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_left _ _)) hω).trans hq.1
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self M) zero_le_two) ht) 1) ht
    have hU : ENNReal.ofReal (q h ω) ≤ U h ω := by
      unfold U
      rw [← he, ← ENNReal.ofReal_mul' hω]
      exact ENNReal.ofReal_le_ofReal (by simpa only [max_eq_left ht] using hq.2)
    unfold f
    rw [min_eq_right hU, max_eq_right hL, ENNReal.toReal_ofReal hpos]
  · filter_upwards [hp, hw.ae_eq_mk] with ω hω he
    change W ω = Z ω at he
    have hZ : 0 ≤ Z ω := (show 0 ≤ W ω from hω).trans_eq he
    rw [he, ← ENNReal.toReal_ofReal hZ]
    refine tendsto_of_interval_bounds (M := |M|) ENNReal.ofReal_ne_top ?_
    intro h ht _
    have hlu : L h ω ≤ U h ω :=
      mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right ht
        (sub_le_self _ (by positivity)))) _
    exact ⟨le_max_left _ _, max_le hlu (min_le_left _ _)⟩

/-- We choose versions of the conditional probabilities of two or more
jumps with almost sure first-order coefficient zero. -/
theorem exists_measurable_zero_rate_version (hq : ∀ h, Measurable[m] (q h))
    (hb : ∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∀ᵐ ω ∂P, 0 ≤ q h ω ∧ q h ω ≤ 2 * M^2 * h^2) :
    ∃ Q : ℝ → Ω → ℝ, (∀ h, Measurable[m] (Q h)) ∧ (∀ h, Q h =ᵐ[P] q h) ∧
      ∀ᵐ ω ∂P, Tendsto (fun h ↦ Q h ω / h) (𝓝[>] 0) (𝓝 0) := by
  let f := fun h ω ↦ min (ENNReal.ofReal (2 * M^2 * h^2)) (ENNReal.ofReal (q h ω))
  have hf (h : ℝ) : Measurable[m] (f h) := measurable_const.min (hq h).ennreal_ofReal
  refine exists_version_of_limit (f := f) (W := fun _ ↦ 0) hq hf ?_ ?_
  · intro h ht h1
    filter_upwards [hb h ht h1] with ω hq
    unfold f
    rw [min_eq_right (ENNReal.ofReal_le_ofReal hq.2), ENNReal.toReal_ofReal hq.1]
  · refine Eventually.of_forall fun ω ↦ ?_
    refine tendsto_zero_of_quadratic (M := M) ENNReal.one_ne_top ?_
    intro h _ _
    rw [mul_one]
    exact min_le_left _ _

/-- We combine versions on the countable partition by the current
position X. For each h we recover the conditional probability of D h.
The first-order coefficient is zero almost surely on all parts at once. -/
theorem exists_conditional_zero_rate_of_partition {V : Type*} [Countable V]
    [IsProbabilityMeasure P] {X : Ω → V} {D : ℝ → Set Ω}
    (hX : ∀ v, MeasurableSet[m] {ω | X ω = v})
    (hD : ∀ h, NullMeasurableSet (D h) P)
    (hv : ∀ v, ∃ Q : ℝ → Ω → ℝ, (∀ h, Measurable[m] (Q h)) ∧
      (∀ h, Q h =ᵐ[P] P[({ω | X ω = v} ∩ D h).indicator (fun _ ↦ (1 : ℝ)) | m]) ∧
      ∀ᵐ ω ∂P, Tendsto (fun h ↦ Q h ω / h) (𝓝[>] 0) (𝓝 0)) :
    ∃ Q : ℝ → Ω → ℝ, (∀ h, Measurable[m] (Q h)) ∧
      (∀ h, Q h =ᵐ[P] P[(D h).indicator (fun _ ↦ (1 : ℝ)) | m]) ∧
      ∀ᵐ ω ∂P, Tendsto (fun h ↦ Q h ω / h) (𝓝[>] 0) (𝓝 0) := by
  choose Q hQ he hl using hv
  refine ⟨fun h ω ↦ Q (X ω) h ω, ?_, ?_, ?_⟩
  · intro h s hs
    rw [show (fun ω ↦ Q (X ω) h ω) ⁻¹' s =
        ⋃ v, {ω | X ω = v} ∩ (Q v h ⁻¹' s) by
      ext ω
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun hω ↦ ⟨X ω, rfl, hω⟩, fun ⟨v, hω, hv⟩ ↦ hω.symm ▸ hv⟩]
    exact MeasurableSet.iUnion fun v ↦ (hX v).inter (hQ v h hs)
  · intro h
    have hi : Integrable ((D h).indicator (fun _ ↦ (1 : ℝ))) P :=
      (integrable_const _).indicator₀ (hD h)
    have hpart (v : V) :
        Q v h =ᵐ[P] {ω | X ω = v}.indicator (P[(D h).indicator (fun _ ↦ (1 : ℝ)) | m]) := by
      refine (he v h).trans ?_
      rw [← Set.indicator_indicator]
      exact condExp_indicator hi (hX v)
    filter_upwards [ae_all_iff.mpr hpart] with ω hω
    exact (hω (X ω)).trans (indicator_of_mem (show ω ∈ {w | X w = X ω} from rfl) _)
  · filter_upwards [ae_all_iff.mpr hl] with ω hω
    exact hω (X ω)

end NonlinearVRJP
