/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Independence.InfinitePi
public import NonlinearVRJP.Construction.ClockLaw

/-!
# Independence of the clock sequences on the directed edges

In Section 2 of `paper/main.tex`, lines 225–227, we have an array of
independent clocks. We group the clocks by directed edge, allowing clocks
which are measurable only after completion of the probability space.
-/

public section

open MeasureTheory ProbabilityTheory

namespace NonlinearVRJP

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {χ : ι → ℕ → Ω → ℝ}

private lemma iIndepFun_clockSequences_of_measurable
    (hind : iIndepFun (fun p : ι × ℕ ↦ χ p.1 p.2) P) (hm : ∀ i k, Measurable (χ i k)) :
    iIndepFun (fun i ω k ↦ χ i k ω) P := by
  have := hind.isProbabilityMeasure
  have hrow (i : ι) : iIndepFun (χ i) P :=
    hind.precomp (g := fun k ↦ (i, k)) (fun _ _ h ↦ congrArg Prod.snd h)
  have heq : (MeasurableEquiv.curry ι ℕ ℝ) ∘ (fun ω (p : ι × ℕ) ↦ χ p.1 p.2 ω) =
      fun ω i k ↦ χ i k ω := rfl
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i ↦ Measurable.of_eval (hm i)),
    ← heq, ← Measure.map_map (by fun_prop) (by fun_prop),
    hind.map_fun_eq_infinitePi_map (fun p ↦ hm _ _),
    Measure.infinitePi_map_curry (fun i k ↦ P.map (χ i k))]
  exact congrArg Measure.infinitePi (funext fun i ↦
    ((hrow i).map_fun_eq_infinitePi_map (hm i)).symm)

/-- We may regard a family of independent real clocks as independent sequences,
one per directed edge. -/
theorem iIndepFun_clockSequences
    (hind : iIndepFun (fun p : ι × ℕ ↦ χ p.1 p.2) P)
    (hm : ∀ i k, AEMeasurable (χ i k) P) :
    iIndepFun (fun i ω k ↦ χ i k ω) P := by
  let Y := fun i k ↦ (hm i k).mk (χ i k)
  have hi : iIndepFun (fun p : ι × ℕ ↦ Y p.1 p.2) P :=
    hind.congr fun p ↦ (hm p.1 p.2).ae_eq_mk
  refine (iIndepFun_clockSequences_of_measurable hi fun i k ↦
    (hm i k).measurable_mk).congr ?_
  intro i
  filter_upwards [ae_all_iff.mpr (fun k ↦ (hm i k).ae_eq_mk)] with ω hω
  exact funext fun k ↦ (hω k).symm

/-- Disjoint sets of edges carry independent arrays of clocks. -/
theorem indepFun_clockSequences [Countable ι]
    (hind : iIndepFun (fun p : ι × ℕ ↦ χ p.1 p.2) P)
    (hm : ∀ i k, AEMeasurable (χ i k) P) {S T : Set ι} (hst : Disjoint S T) :
    IndepFun (fun ω (i : S) k ↦ χ i k ω) (fun ω (i : T) k ↦ χ i k ω) P := by
  let X := fun i ω k ↦ χ i k ω
  have hX : ∀ i, AEMeasurable (X i) P := fun i ↦ aemeasurable_pi_iff.mpr (hm i)
  have hi := (iIndepFun_clockSequences hind hm).congr (fun i ↦ (hX i).ae_eq_mk)
  have heq (A : Set ι) : (fun ω (i : A) ↦ (hX i).mk (X i) ω) =ᵐ[P] fun ω (i : A) ↦ X i ω := by
    filter_upwards [ae_all_iff.mpr (fun i ↦ (hX i).ae_eq_mk)] with ω hω
    exact funext fun i ↦ (hω i).symm
  exact (hi.indepFun_set S T hst (fun i ↦ (hX i).measurable_mk)).congr (heq S) (heq T)

/-- The first clock on `e` has the same exponential tail after restricting to
an event determined by clocks whose initial vertex is different from `e.fst`. -/
theorem prob_inter_firstClock_gt {V : Type*} [Countable V] {G : SimpleGraph V}
    {χ : G.Dart → ℕ → Ω → ℝ} (e : G.Dart) (A : ℝ) (hA : 0 ≤ A)
    (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hlaw : ∀ f k, HasLaw (χ f k) (expMeasure 1) P) {B : Set Ω}
    (hB : MeasurableSet[MeasurableSpace.comap
      (fun ω (f : {f : G.Dart // f.fst ≠ e.fst}) k ↦ χ f k ω) inferInstance] B) :
    P.real (B ∩ {ω | A < χ e 0 ω}) = P.real B * Real.exp (-A) := by
  have : Countable G.Dart := SimpleGraph.Dart.toProd_injective.countable
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have ht : P.real {ω | A < χ e 0 ω} = Real.exp (-A) := by
    rw [(hlaw e 0).measureReal_eq (p := fun x ↦ A < x) measurableSet_Ioi]
    change (expMeasure 1).real (Set.Ioi A) = _
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
      cdf_expMeasure_eq zero_lt_one, ite_eq_left hA, sub_sub_cancel, one_mul]
  let S := {f : G.Dart | f.fst ≠ e.fst}
  let T : Set G.Dart := {e}
  have hd : Disjoint S T := Set.disjoint_singleton_right.mpr (fun h ↦ h rfl)
  let a : T := ⟨e, rfl⟩
  let E := {x : T → ℕ → ℝ | A < x a 0}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    ((measurable_pi_apply 0).comp (measurable_pi_apply a))
  obtain ⟨D, hD, rfl⟩ := hB
  rw [← ht]
  have hi := indepFun_clockSequences hind (fun f k ↦ (hlaw f k).aemeasurable) hd
  exact (congrArg ENNReal.toReal (hi.measure_inter_preimage_eq_mul D E hD hE)).trans
    ENNReal.toReal_mul

end NonlinearVRJP
