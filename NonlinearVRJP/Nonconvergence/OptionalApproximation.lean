/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalSampling

/-!
# Sampling at bounded stopping times

For Proposition 4.1 (`paper/main.tex`, lines 612–658) we round a stopping
time up to the next point on a uniform grid and truncate at a fixed horizon.
We apply Mathlib's optional sampling theorem for countable ranges. We then
pass to the original stopping time by right continuity and uniform integrability.
-/

public section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace NonlinearVRJP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ} {S : Ω → ℝ≥0} {T : ℝ≥0}

private noncomputable def nextPoint (T : ℝ≥0) (n : ℕ) (u : ℝ≥0) : ℝ≥0 :=
  min T (⌈u * (n + 1 : ℝ≥0)⌉₊ / (n + 1 : ℝ≥0))

private lemma nextPoint_le (n : ℕ) (u : ℝ≥0) : nextPoint T n u ≤ T :=
  min_le_left _ _

private lemma le_nextPoint (n : ℕ) {u : ℝ≥0} (hu : u ≤ T) : u ≤ nextPoint T n u :=
  le_min hu ((le_div_iff₀ (by positivity : 0 < (n : ℝ≥0) + 1)).mpr (Nat.le_ceil _))

private lemma tendsto_nextPoint {u : ℝ≥0} (hu : u ≤ T) :
    Tendsto (fun n ↦ nextPoint T n u) atTop (𝓝[≥] u) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ le_nextPoint n hu⟩
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_add u
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n ↦ le_nextPoint n hu) (fun n ↦ (min_le_right _ _).trans ?_)
  have h : 0 < (n : ℝ≥0) + 1 := by positivity
  rw [div_le_iff₀ h, add_mul, div_mul_cancel₀ _ h.ne']
  exact (Nat.ceil_lt_add_one (by positivity)).le

private lemma nextPoint_stopping
    (hS : IsStoppingTime ℱ (fun ω ↦ (S ω : WithTop ℝ≥0))) (T : ℝ≥0) (n : ℕ) :
    IsStoppingTime ℱ (fun ω ↦ (nextPoint T n (S ω) : WithTop ℝ≥0)) := by
  intro t
  by_cases ht : T ≤ t
  · simp only [WithTop.coe_le_coe, fun ω ↦ (nextPoint_le n (S ω)).trans ht,
      ofPred_true, MeasurableSet.univ]
  let d : ℝ≥0 := n + 1
  have hd : 0 < d := by unfold d; positivity
  let r := (⌊t * d⌋₊ : ℝ≥0) / d
  have hr : r ≤ t := (div_le_iff₀ hd).mpr (Nat.floor_le (by positivity))
  refine (ℱ.mono hr _ (hS r)).congr ?_
  ext ω
  simp only [mem_ofPred_eq, WithTop.coe_le_coe, r, le_div_iff₀ hd]
  change S ω * d ≤ (⌊t * d⌋₊ : ℝ≥0) ↔ min T ((⌈S ω * d⌉₊ : ℝ≥0) / d) ≤ t
  rw [min_le_iff, or_iff_right ht, div_le_iff₀ hd,
    ← Nat.le_floor_iff (show 0 ≤ t * d by positivity), Nat.ceil_le]

omit mΩ in
private lemma nextPoint_countable (S : Ω → ℝ≥0) (T : ℝ≥0) (n : ℕ) :
    (range fun ω ↦ (nextPoint T n (S ω) : WithTop ℝ≥0)).Countable := by
  refine (countable_range (fun k : ℕ ↦ (min T ((k : ℝ≥0) / (n + 1 : ℝ≥0)) : WithTop ℝ≥0))).mono ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨⌈S ω * (n + 1 : ℝ≥0)⌉₊, rfl⟩

private lemma nextPoint_condExp (hm : Martingale M ℱ P)
    (hS : IsStoppingTime ℱ (fun ω ↦ (S ω : WithTop ℝ≥0))) (T : ℝ≥0) (n : ℕ) :
    (fun ω ↦ M (nextPoint T n (S ω)) ω) =ᵐ[P]
      P[M T | (nextPoint_stopping hS T n).measurableSpace] :=
  hm.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
    (nextPoint_stopping hS T n) (fun ω ↦ WithTop.coe_le_coe.mpr (nextPoint_le n (S ω)))
    (nextPoint_countable S T n)

variable [ℱ.IsComplete P]

private lemma measurable_stopped_min (hm : Martingale M ℱ P)
    (hp : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ M t ω))
    (hS : IsStoppingTime ℱ (fun ω ↦ (S ω : WithTop ℝ≥0))) (t : ℝ≥0) :
    Measurable[ℱ t] (fun ω ↦ M (min (S ω) t) ω) := by
  let U := fun ω ↦ min (S ω) t
  have hU : IsStoppingTime ℱ (fun ω ↦ (U ω : WithTop ℝ≥0)) := by
    simpa only [U, WithTop.coe_min] using hS.min (isStoppingTime_const ℱ t)
  let f := fun n ↦ P[M t | (nextPoint_stopping hU t n).measurableSpace]
  have hf (n : ℕ) : Measurable[ℱ t] (f n) := by
    have hle := (nextPoint_stopping hU t n).measurableSpace_le_of_le_const (i := t)
      (fun ω ↦ WithTop.coe_le_coe.mpr (nextPoint_le n (U ω)))
    exact stronglyMeasurable_condExp.measurable.mono hle le_rfl
  intro A hA
  refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) ((Measurable.liminf hf) hA) ?_
  filter_upwards [hp, ae_all_iff.mpr (nextPoint_condExp hm hU t)] with ω hω he
  have hl : Tendsto (fun n ↦ f n ω) atTop (𝓝 (M (U ω) ω)) :=
    (Tendsto.comp (continuousWithinAt_Ioi_iff_Ici.mp (hω.1 (U ω)))
      (tendsto_nextPoint (T := t) (min_le_right (S ω) t))).congr he
  exact iff_of_eq (congrArg (fun x ↦ x ∈ A) hl.liminf_eq.symm)

/-- We check measurability at a stopping time by truncating at deterministic times. -/
theorem measurable_stopped_cadlag (hm : Martingale M ℱ P)
    (hp : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ M t ω))
    (hS : IsStoppingTime ℱ (fun ω ↦ (S ω : WithTop ℝ≥0))) (hu : ∀ ω, S ω ≤ T) :
    Measurable[hS.measurableSpace] (fun ω ↦ M (S ω) ω) := by
  intro A hA
  refine ⟨le_iSup ℱ T _ ?_, fun t ↦ ?_⟩
  · simpa only [min_eq_left (hu _)] using (measurable_stopped_min hm hp hS T hA)
  · refine (((measurable_stopped_min hm hp hS t) hA).inter (hS t)).congr ?_
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, WithTop.coe_le_coe]
    exact and_congr_left fun h ↦ by rw [min_eq_left h]

/-- We identify the value at a bounded stopping time with the conditional
expectation at the terminal time. The conditional expectations along
the grids are uniformly integrable, so we can pass to the limit in L¹. -/
theorem stopped_ae_eq_condExp_of_cadlag (hm : Martingale M ℱ P)
    (hp : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ M t ω))
    (hS : IsStoppingTime ℱ (fun ω ↦ (S ω : WithTop ℝ≥0))) (hu : ∀ ω, S ω ≤ T) :
    (fun ω ↦ M (S ω) ω) =ᵐ[P] P[M T | hS.measurableSpace] := by
  let f := fun n ↦ P[M T | (nextPoint_stopping hS T n).measurableSpace]
  let g := fun ω ↦ M (S ω) ω
  have hui : UniformIntegrable f 1 P :=
    (hm.integrable T).uniformIntegrable_condExp
      (fun n ↦ (nextPoint_stopping hS T n).measurableSpace_le)
  have ht : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)) := by
    filter_upwards [hp, ae_all_iff.mpr (nextPoint_condExp hm hS T)] with ω hω he
    exact (Tendsto.comp (continuousWithinAt_Ioi_iff_Ici.mp (hω.1 (S ω)))
      (tendsto_nextPoint (hu ω))).congr he
  have hgi := hui.memLp_of_ae_tendsto ht
  have hL := tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top
    hui.aestronglyMeasurable hgi hui.unifIntegrable
    (tendstoInMeasure_of_tendsto_ae hui.aestronglyMeasurable ht)
  have hg : P[g | hS.measurableSpace] = g := condExp_of_stronglyMeasurable
    hS.measurableSpace_le (measurable_stopped_cadlag hm hp hS hu).stronglyMeasurable
    (hgi.integrable le_rfl)
  symm
  rw [← sub_ae_eq_zero, ← eLpNorm_eq_zero_iff (one_ne_zero : (1 : ENNReal) ≠ 0)]
  refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hL ?_) zero_le
  refine Eventually.of_forall fun n ↦ ?_
  have hle := hS.measurableSpace_mono (nextPoint_stopping hS T n)
    (fun ω ↦ WithTop.coe_le_coe.mpr (le_nextPoint n (hu ω)))
  have he : P[f n | hS.measurableSpace] =ᵐ[P] P[M T | hS.measurableSpace] :=
    condExp_condExp_of_le hle (nextPoint_stopping hS T n).measurableSpace_le
  have he' : P[f n - g | hS.measurableSpace] =ᵐ[P] P[M T | hS.measurableSpace] - g := by
    refine (condExp_sub integrable_condExp (hgi.integrable le_rfl) _).trans ?_
    rw [hg]
    exact he.sub EventuallyEq.rfl
  exact (eLpNorm_congr_ae he').symm.le.trans (eLpNorm_condExp_le_eLpNorm _ le_rfl)

end NonlinearVRJP
