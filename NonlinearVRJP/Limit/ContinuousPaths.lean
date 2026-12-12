/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Limit.LocalTime
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Continuous versions of the fluctuations

In Theorem 1.3 (`paper/main.tex`, lines 159–166 and 2251–2253), we regard
the two processes as random continuous functions on the closed interval.
We require agreement with the clock construction simultaneously at every
time on one event of probability one.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

private lemma exists_measurable_path {I E Ω : Type*} [MetricSpace I] [CompactSpace I]
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
    {X : Ω → I → E} (hm : ∀ t, AEMeasurable (fun ω ↦ X ω t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (X ω)) :
    ∃ Y : Ω → C(I, E), Measurable Y ∧ ∀ᵐ ω ∂P, ∀ t, Y ω t = X ω t := by
  classical
  let Y := fun ω ↦ if h : Continuous (X ω) then (⟨X ω, h⟩ : C(I, E)) else 0
  have he : ∀ᵐ ω ∂P, ∀ t, Y ω t = X ω t := by
    filter_upwards [hc] with ω h
    simp [Y, h]
  exact ⟨Y, ContinuousMap.measurable_iff_eval.mpr fun t ↦
    ((hm t).congr (he.mono fun ω h ↦ (h t).symm)).nullMeasurable.measurable_of_complete, he⟩

variable {V Ω : Type*} [Fintype V] [Nontrivial V]
  {G : SimpleGraph V} [G.LocallyFinite]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
  {α : ℝ} {ϑ : V → ℝ}

/-- We choose measurable continuous paths for both the transformed
fluctuations and the rescaled deviations of the local times. -/
theorem exists_continuous_fluctuation_paths (hconn : G.Connected) (hϑ : ∀ v, 0 < ϑ v)
    (hα : 1 < α) (ρ : V) {y : ℝ → V → ℝ} (hy : Provider.IsOdeSolution ϑ α y)
    (χ : ℕ → G.Dart → ℕ → Ω → ℝ)
    (hind : ∀ n, iIndepFun (fun q : G.Dart × ℕ ↦ χ n q.1 q.2) P)
    (hlaw : ∀ n e k, HasLaw (χ n e k) (expMeasure 1) P) (T : ℝ≥0) :
    let g := neighborSet_nonempty_of_connected hconn
    let N := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)
    let r := fun n ↦ N n ^ ((α + 1) / 2)
    let x := fun n ω (t : ℝ) v ↦ localTime g (fun u ↦ u ^ α) (fun j ↦ N n * ϑ j)
      ρ (fun e k ↦ χ (n+1) e k ω) v (N n * t) / N n
    let Z := fun n ω t ↦ fluctuationDifference α (r n) ρ (x n ω t) ϑ
    ∃ U W : ℕ → Ω → C(Icc (0 : ℝ) (T : ℝ), V → ℝ),
      (∀ n, Measurable (U n)) ∧ (∀ n, Measurable (W n)) ∧
      ∀ᵐ ω ∂P, ∀ n t, U n ω t = Z n ω t ∧
        W n ω t = fun v ↦ r n * (x n ω t v - y t v) := by
  intro g N r x Z
  let I := Icc (0 : ℝ) (T : ℝ)
  let U := fun n ω (t : I) ↦ Z n ω t
  let W := fun n ω (t : I) v ↦ r n * (x n ω t v - y t v)
  have hm (n : ℕ) (t : I) : AEMeasurable (fun ω ↦ U n ω t) P ∧
      AEMeasurable (fun ω ↦ W n ω t) P := by
    have h := aemeasurable_fluctuation_samples hconn hϑ hα ρ y χ hind hlaw
      (fun _ : Unit ↦ ⟨t, t.2.1⟩)
    have hproj : Measurable (fun z : Unit × V → ℝ ↦ fun v ↦ z ((), v)) :=
      .of_eval fun _ ↦ measurable_pi_apply _
    exact ⟨hproj.comp_aemeasurable (h.1 n), hproj.comp_aemeasurable (h.2 n)⟩
  have hc (n : ℕ) : ∀ᵐ ω ∂P, Continuous (U n ω) ∧ Continuous (W n ω) := by
    filter_upwards [ae_clock_regular hconn P (χ (n+1)) (hind (n+1)) (hlaw (n+1))] with ω h
    have hn : 0 < N n := Nat.cast_pos.mpr (Nat.succ_pos n)
    obtain ⟨hx, hbox⟩ := continuous_rescaled_localTime g hϑ α ρ hn h.1
    have hx' : Continuous (fun t : I ↦ x n ω t) := hx.comp continuous_subtype_val
    have hy' : Continuous (fun t : I ↦ y t) := (hy.continuousOn.mono Icc_subset_Ici_self).domRestrict
    have hf (v : V) : Continuous (fun t : I ↦ fluctuationPhi α (x n ω t v)) :=
      (((continuous_apply v).comp hx').rpow_const (fun t ↦ Or.inl
        ((hϑ v).trans_le (hbox t t.2.1 v).1).ne')).div_const _
    constructor
    · exact continuous_pi fun i ↦ continuous_const.mul
        ((((hf i).sub (hf ρ)).sub continuous_const).add continuous_const)
    · exact continuous_pi fun i ↦ continuous_const.mul
        (((continuous_apply i).comp hx').sub ((continuous_apply i).comp hy'))
  choose U' hu heu using fun n ↦ exists_measurable_path (X := U n)
    (fun t ↦ (hm n t).1) ((hc n).mono fun _ h ↦ h.1)
  choose W' hw hew using fun n ↦ exists_measurable_path (X := W n)
    (fun t ↦ (hm n t).2) ((hc n).mono fun _ h ↦ h.2)
  refine ⟨U', W', hu, hw, ?_⟩
  filter_upwards [ae_all_iff.mpr heu, ae_all_iff.mpr hew] with ω h₁ h₂
  exact fun n t ↦ ⟨h₁ n t, h₂ n t⟩

end NonlinearVRJP
