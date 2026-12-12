/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.RaceMinimum
public import NonlinearVRJP.Construction.Skeleton

/-!
# The first jump of the exponential clock construction

For Proposition 2.1 (`paper/main.tex`, lines 271–310) we apply Lemma B.6 to
the clocks at the starting vertex. We obtain the law of the first jump,
the joint distribution of the remaining clocks at that vertex and the
infinitesimal rate of the first jump to each neighbour.
-/

public section

open MeasureTheory ProbabilityTheory Set SimpleGraph Filter Topology
open scoped ENNReal

namespace NonlinearVRJP

variable {V Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : SimpleGraph V} [G.LocallyFinite] (hG : ∀ v, (G.neighborSet v).Nonempty)
  {w : ℝ → ℝ} {ℓ : V → ℝ} (ρ : V) (hw : ∀ v, 0 < w (ℓ v)) {χ : G.Dart → ℕ → Ω → ℝ}
  (hind : iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P)
  (hl : ∀ e n, HasLaw (χ e n) (expMeasure 1) P)

local notation "S" => (fun ω ↦ skeleton hG w ℓ ρ (fun e n ↦ χ e n ω) 1)
local notation "R" => (∑ i : G.neighborSet ρ, w (ℓ i))

include hw hind hl

/-- Joint law of the time and destination of the first jump together with
the residual clocks on the other outgoing edges of the initial vertex. -/
theorem measure_skeleton_one_residual [DecidableEq V] (j : G.neighborSet ρ)
    {A : Set ℝ} (hA : MeasurableSet A)
    {B : Set (↥(Finset.univ.erase j) → ℝ)} (hB : MeasurableSet B) :
    P {ω | (S ω).pos = j ∧ (S ω).time ∈ A ∧ (fun i : ↥(Finset.univ.erase j) ↦
      (S ω).residual ⟨(ρ, i.val), i.val.property⟩) ∈ B} =
      ENNReal.ofReal (w (ℓ j) / R) * expMeasure R A *
        Measure.pi (fun _ : ↥(Finset.univ.erase j) ↦ expMeasure 1) B := by
  let d : G.neighborSet ρ → G.Dart := fun i ↦ ⟨(ρ, i), i.property⟩
  let E := fun i ↦ χ (d i) 0
  let a := fun i : G.neighborSet ρ ↦ w (ℓ i)
  let U := fun ω ↦ SkeletonState.init ℓ ρ (fun e n ↦ χ e n ω)
  let J : Ω → G.neighborSet ρ := fun ω ↦ (U ω).next hG w
  have hi : iIndepFun E P := by
    refine hind.precomp (g := fun i ↦ (d i, 0)) ?_
    intro i k h
    exact Subtype.ext (congrArg (fun q : G.Dart × ℕ ↦ q.1.snd) h)
  have hJ : ∀ ω i, E (J ω) ω / a (J ω) ≤ E i ω / a i :=
    fun ω i ↦ (U ω).ratio_next_le hG w i
  refine (congrArg P ?_).trans (measure_min_residual hi (fun i ↦ hl (d i) 0)
    (fun i ↦ hw i) hJ j hA hB)
  ext ω
  have ht : (S ω).time = E (J ω) ω / a (J ω) := by
    rw [skeleton_succ_time, skeleton_zero_time, zero_add]
    rfl
  have hp : (S ω).pos = (J ω : V) := rfl
  simp only [mem_ofPred_eq, ht, hp, Subtype.val_inj]
  refine and_congr_right fun hj ↦ and_congr_right fun _ ↦ ?_
  have he (i : ↥(Finset.univ.erase j)) :
      (S ω).residual (d i) = E i ω - a i * (E (J ω) ω / a (J ω)) := by
    have hne : (i.val : V) ≠ (J ω : V) := by
      rw [hj]
      exact fun h ↦ (Finset.mem_erase.mp i.property).1 (Subtype.ext h)
    change ((U ω).step hG w (fun e n ↦ χ e n ω)).residual (d i) = _
    simp only [SkeletonState.step, ite_eq_left (show (d i).fst = (U ω).pos from rfl),
      ite_eq_right (show (d i).snd ≠ ((U ω).next hG w : V) from hne)]
    rfl
  exact iff_of_eq (congrArg (fun x ↦ x ∈ B) (funext he))

/-- The first holding time is exponential with rate equal to the sum of
the neighbour weights and independent of the destination. -/
theorem measure_skeleton_one (j : G.neighborSet ρ) {A : Set ℝ} (hA : MeasurableSet A) :
    P {ω | (S ω).pos = j ∧ (S ω).time ∈ A} =
      ENNReal.ofReal (w (ℓ j) / R) * expMeasure R A := by
  classical
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  simpa only [mem_univ, and_true, measure_univ, mul_one] using
    measure_skeleton_one_residual hG ρ hw hind hl j hA MeasurableSet.univ

/-- First-order jump probability from the starting vertex to j. This concerns
the first jump, allowing further jumps before the observation time. -/
theorem tendsto_first_jump_rate (j : G.neighborSet ρ) :
    Tendsto (fun t ↦ P.real {ω | (S ω).pos = j ∧ (S ω).time ≤ t} / t)
      (𝓝[>] 0) (𝓝 (w (ℓ j))) := by
  have : Nonempty (G.neighborSet ρ) := ⟨j⟩
  have hR : 0 < R := Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
  have : IsProbabilityMeasure (expMeasure R) := isProbabilityMeasure_expMeasure hR
  have hd := (hasDerivAt_neg_exp_mul_exp (r := R) (x := 0)).tendsto_slope_zero_right
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one] at hd
  have he := hd.const_mul (w (ℓ j) / R)
  rw [div_mul_cancel₀ _ hR.ne'] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  change _ = (P {ω | (S ω).pos = j ∧ (S ω).time ∈ Iic t}).toReal / t
  rw [measure_skeleton_one hG ρ hw hind hl j measurableSet_Iic, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_pos (hw j) hR).le]
  change _ = _ * (expMeasure R).real (Iic t) / t
  rw [← cdf_eq_real, cdf_expMeasure_eq hR, ite_eq_left ht.le]
  simp only [zero_add, smul_eq_mul]
  ring

end NonlinearVRJP
