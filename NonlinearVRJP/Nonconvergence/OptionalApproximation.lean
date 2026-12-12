/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Sampling at bounded stopping times

For Proposition 4.1 (`paper/main.tex`, lines 612–658) we round a stopping
time up to the next point on a uniform grid and truncate at a fixed horizon.
We apply Mathlib's optional sampling theorem for countable ranges. We then
pass to the original stopping time by right continuity and dominated convergence.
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

/-- The value of a càdlàg martingale at a bounded stopping time
is the conditional expectation of its value at the horizon T.
We assume an almost sure uniform bound up to T. -/
theorem stopped_ae_eq_condExp (hm : Martingale M ℱ P)
    (hp : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ M t ω))
    (hb : ∃ K : ℝ, ∀ᵐ ω ∂P, ∀ t ≤ T, |M t ω| ≤ K)
    (hS : IsStoppingTime ℱ (fun ω ↦ (S ω : WithTop ℝ≥0))) (hu : ∀ ω, S ω ≤ T) :
    (fun ω ↦ M (S ω) ω) =ᵐ[P] P[M T | hS.measurableSpace] := by
  obtain ⟨K, hK⟩ := hb
  have hme := (measurable_stopped_cadlag hm hp hS hu).stronglyMeasurable
  have hi : Integrable (fun ω ↦ M (S ω) ω) P := by
    refine Integrable.of_bound (hme.mono hS.measurableSpace_le).aestronglyMeasurable K ?_
    exact hK.mono fun ω h ↦ by rw [Real.norm_eq_abs]; exact h _ (hu ω)
  refine ae_eq_condExp_of_forall_setIntegral_eq hS.measurableSpace_le (hm.integrable T)
    (fun _ _ _ ↦ hi.integrableOn) ?_ hme.aestronglyMeasurable
  intro A hA _
  let f := fun n ω ↦ M (nextPoint T n (S ω)) ω
  have he (n : ℕ) : (∫ ω in A, f n ω ∂P) = ∫ ω in A, M T ω ∂P := by
    have hle := hS.measurableSpace_mono (nextPoint_stopping hS T n)
      (fun ω ↦ WithTop.coe_le_coe.mpr (le_nextPoint n (hu ω)))
    exact (integral_congr_ae (ae_restrict_of_ae (nextPoint_condExp hm hS T n))).trans
      (setIntegral_condExp (nextPoint_stopping hS T n).measurableSpace_le (hm.integrable T)
        (hle A hA))
  have ht : Tendsto (fun n ↦ ∫ ω in A, f n ω ∂P) atTop (𝓝 (∫ ω in A, M (S ω) ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ K) ?_ (integrable_const _) ?_ ?_
    · exact fun n ↦
        (integrable_condExp.congr (nextPoint_condExp hm hS T n).symm).integrableOn.aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_of_ae hK] with ω hω
      rw [Real.norm_eq_abs]
      exact hω _ (nextPoint_le n (S ω))
    · filter_upwards [ae_restrict_of_ae hp] with ω hω
      exact Tendsto.comp (continuousWithinAt_Ioi_iff_Ici.mp (hω.1 (S ω))) (tendsto_nextPoint (hu ω))
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n ↦ (he n).symm)

end NonlinearVRJP
