/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Limit.ContinuousPaths
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Recovery of the local time fluctuations on continuous path space

For Theorem 1.3 (`paper/main.tex`, lines 2294–2307), we centre a path at
each time with weights proportional to the reinforcement along the ODE
solution. We prove continuity of this map in the uniform norm and apply
Slutsky's theorem using the uniform recovery estimate of line 2306.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace NonlinearVRJP

variable {V Ω : Type*} [Fintype V] [Nontrivial V] {α : ℝ} {ϑ : V → ℝ}

private lemma exists_continuous_weighted_centring (hϑ : ∀ v, 0 < ϑ v)
    {y : ℝ → V → ℝ} (hy : Provider.IsOdeSolution ϑ α y) (T : ℝ≥0) :
    ∃ F : C(Icc (0 : ℝ) (T : ℝ), V → ℝ) → C(Icc (0 : ℝ) (T : ℝ), V → ℝ),
      Continuous F ∧ ∀ z t v, F z t v = -(y t v ^ α) *
        (z t v - (∑ u, y t u ^ α * z t u) / ∑ u, y t u ^ α) := by
  let I := Icc (0 : ℝ) (T : ℝ)
  have hy' : Continuous (fun t : I ↦ y t) := (hy.continuousOn.mono Icc_subset_Ici_self).domRestrict
  have hp (t : I) (v : V) : 0 < y t v := (hϑ v).trans_le (hy.ge hϑ t t.2.1 v)
  have hs (t : I) : 0 < ∑ u, y t u ^ α :=
    Finset.sum_pos (fun u _ ↦ Real.rpow_pos_of_pos (hp t u) _) Finset.univ_nonempty
  let f := fun p : C(I, V → ℝ) × I ↦ fun v ↦ -(y p.2 v ^ α) *
    (p.1 p.2 v - (∑ u, y p.2 u ^ α * p.1 p.2 u) / ∑ u, y p.2 u ^ α)
  have hw (u : V) : Continuous (fun p : C(I, V → ℝ) × I ↦ y p.2 u ^ α) :=
    ((continuous_apply u).comp (hy'.comp continuous_snd)).rpow_const
      (fun p ↦ Or.inl (hp p.2 u).ne')
  have hz (u : V) : Continuous (fun p : C(I, V → ℝ) × I ↦ p.1 p.2 u) :=
    (continuous_apply u).comp continuous_eval
  have hf : Continuous f :=
    continuous_pi fun v ↦ (hw v).neg.mul ((hz v).sub
      ((continuous_finsetSum _ fun u _ ↦ (hw u).mul (hz u)).div
        (continuous_finsetSum _ fun u _ ↦ hw u) (fun p ↦ (hs p.2).ne')))
  let F := (⟨f, hf⟩ : C(C(I, V → ℝ) × I, V → ℝ)).curry
  exact ⟨F, F.continuous, fun _ _ _ ↦ rfl⟩

variable {G : SimpleGraph V} [G.LocallyFinite] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- On the closed time interval we transfer convergence in distribution of the
transformed paths to convergence in distribution of the local time fluctuations. -/
theorem tendstoInDistribution_localTime_paths_of_transformed
    (hconn : G.Connected) (hϑ : ∀ v, 0 < ϑ v) (hα : 1 < α) (ρ : V)
    {y : ℝ → V → ℝ} (hy : Provider.IsOdeSolution ϑ α y)
    (χ : ℕ → G.Dart → ℕ → Ω → ℝ)
    (hind : ∀ n, iIndepFun (fun q : G.Dart × ℕ ↦ χ n q.1 q.2) P)
    (hlaw : ∀ n e k, HasLaw (χ n e k) (expMeasure 1) P)
    {T : ℝ≥0} (hT : 0 < T)
    {U W : ℕ → Ω → C(Icc (0 : ℝ) (T : ℝ), V → ℝ)}
    {Q : Measure C(Icc (0 : ℝ) (T : ℝ), V → ℝ)} [IsProbabilityMeasure Q]
    (hw : ∀ n, Measurable (W n))
    (hu : TendstoInDistribution U atTop id (fun _ ↦ P) Q) :
    let g := neighborSet_nonempty_of_connected hconn
    let N := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)
    let r := fun n ↦ N n ^ ((α + 1) / 2)
    let x := fun n ω (t : ℝ) v ↦ localTime g (fun u ↦ u ^ α) (fun j ↦ N n * ϑ j)
      ρ (fun e k ↦ χ (n+1) e k ω) v (N n * t) / N n
    let Z := fun n ω t ↦ fluctuationDifference α (r n) ρ (x n ω t) ϑ
    (∀ᵐ ω ∂P, ∀ n t, U n ω t = Z n ω t ∧
      W n ω t = fun v ↦ r n * (x n ω t v - y t v)) →
    ∃ F : C(Icc (0 : ℝ) (T : ℝ), V → ℝ) → C(Icc (0 : ℝ) (T : ℝ), V → ℝ),
      Continuous F ∧ (∀ z t v, F z t v = -(y t v ^ α) *
        (z t v - (∑ u, y t u ^ α * z t u) / ∑ u, y t u ^ α)) ∧
      TendstoInDistribution W atTop F (fun _ ↦ P) Q := by
  intro g N r x Z he
  obtain ⟨F, hf, hF⟩ := exists_continuous_weighted_centring hϑ hy T
  refine ⟨F, hf, hF, tendstoInDistribution_of_tendstoInMeasure_sub W F
    (hu.continuous_comp hf) ?_ (fun n ↦ (hw n).aemeasurable)⟩
  let E := fun n ω t i ↦ r n * (x n ω t i - y t i) + y t i ^ α *
    (Z n ω t i - (∑ j, y t j ^ α * Z n ω t j) / ∑ j, y t j ^ α)
  refine tendstoInMeasure_iff_norm.mpr fun ε hε ↦ ?_
  have hlim : Tendsto (fun n ↦ P {ω | ∃ t ∈ Icc 0 (T : ℝ), ε / 2 < ‖E n ω t‖})
      atTop (𝓝 0) := (tendsto_measure_localTime_recovery hconn hϑ hα ρ hy.1 hy.2 P χ hind
        hlaw (NNReal.coe_pos.mpr hT) _ (half_pos hε)).comp (tendsto_add_atTop_nat 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) (fun n ↦ measure_mono_ae ?_)
  filter_upwards [he] with ω hω
  intro h
  simp only [Pi.sub_apply, Function.comp_apply, Pi.zero_apply, sub_zero] at h
  by_contra hbad
  have hnorm : ‖W n ω - F (U n ω)‖ ≤ ε / 2 := by
    refine (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun t ↦ ?_
    have hid : (W n ω - F (U n ω)) t = E n ω t := by
      funext v
      simp only [ContinuousMap.sub_apply, Pi.sub_apply, hF, (hω n t).1,
        (hω n t).2, E, neg_mul, sub_neg_eq_add]
    rw [hid]
    exact le_of_not_gt fun hlt ↦ hbad ⟨t, t.2, hlt⟩
  exact (half_lt_self hε).not_ge (h.trans hnorm)

end NonlinearVRJP
