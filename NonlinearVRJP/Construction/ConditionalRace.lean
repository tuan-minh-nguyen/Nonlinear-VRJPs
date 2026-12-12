/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.RaceProduct
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Conditioning the exponential minimum on the observed history

At a jump of the process in Proposition 2.1 (`paper/main.tex`, lines
275–298), the rates are functions of the observed history. The set B may
test the history and holding time jointly, in particular by comparing
the next jump time with a deterministic time.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace NonlinearVRJP

/-- The joint law of the next waiting time and its minimiser for positive
rates determined by the history H. We assume the residual clocks have
product law independently of H. -/
theorem measure_conditional_race {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype ι] {P : Measure Ω} {H : Ω → α} {R : Ω → ι → ℝ}
    (hH : AEMeasurable H P) (hR : AEMeasurable R P)
    (hind : P.map (fun ω ↦ (H ω, R ω)) =
      (P.map H).prod (Measure.pi (fun _ : ι ↦ expMeasure 1)))
    (r : α → ι → ℝ) (hm : ∀ i, Measurable (fun z ↦ r z i))
    (hr : ∀ z i, 0 < r z i) (j : ι) {B : Set (α × ℝ)} (hB : MeasurableSet B) :
    P {ω | (H ω, R ω j / r (H ω) j) ∈ B ∧
      ∀ i, i ≠ j → R ω j / r (H ω) j < R ω i / r (H ω) i} =
      ∫⁻ ω, ENNReal.ofReal (r (H ω) j / ∑ i, r (H ω) i) *
        expMeasure (∑ i, r (H ω) i) {u | (H ω, u) ∈ B} ∂P := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let Q := Measure.pi (fun _ : ι ↦ expMeasure 1)
  let T (i : ι) (p : α × (ι → ℝ)) := p.2 i / r p.1 i
  have hT (i) : Measurable (T i) :=
    ((measurable_pi_apply i).comp measurable_snd).div ((hm i).comp measurable_fst)
  let D := {p : α × (ι → ℝ) | (p.1, T j p) ∈ B ∧ ∀ i, i ≠ j → T j p < T i p}
  have hD : MeasurableSet D := by
    simp only [D, ofPred_and]
    refine ((measurable_fst.prodMk (hT j)) hB).inter ?_
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (hT j) (hT i)
  have hs : Measurable (fun z ↦ Q (Prod.mk z ⁻¹' D)) :=
    measurable_measure_prodMk_left hD
  refine (Measure.map_apply_of_aemeasurable (hH.prodMk hR) hD).symm.trans ?_
  rw [hind, Measure.prod_apply hD, lintegral_map' hs.aemeasurable hH]
  refine lintegral_congr fun ω ↦ ?_
  exact measure_pi_strict_min (hr (H ω)) j (measurable_prodMk_left hB)

end NonlinearVRJP
