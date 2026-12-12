/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.LocalTimeRecovery
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import NonlinearVRJP.Construction.Measurability

/-!
# Finite-dimensional distributions of the local time fluctuations

For Theorem 1.3 (`paper/main.tex`, lines 2294–2307), we recover the joint law
at finitely many times from that of the transformed fluctuations. At each
time we centre the transformed fluctuations with weights proportional to
the reinforcement along the deterministic solution. We then apply Slutsky's
theorem using the uniform estimate in line 2306.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace NonlinearVRJP

variable {ι V Ω : Type*} [Fintype ι] [Fintype V] [MeasurableSpace Ω] {P : Measure Ω}

private lemma tendstoInMeasure_samples {T : ℝ≥0} {τ : ι → ℝ≥0} (hτ : ∀ i, τ i ≤ T)
    (E : ℕ → Ω → ℝ → V → ℝ)
    (hE : ∀ ε > (0 : ℝ), Tendsto
      (fun n ↦ P {ω | ∃ t ∈ Icc 0 (T : ℝ), ε < ‖E n ω t‖}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω (p : ι × V) ↦ E n ω (τ p.1) p.2) atTop 0 := by
  refine tendstoInMeasure_iff_norm.mpr fun ε hε ↦ ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hE _ (half_pos hε)) (fun _ ↦ zero_le) (fun n ↦ measure_mono ?_)
  intro ω hω
  simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω
  by_contra h
  have hb : ‖fun p : ι × V ↦ E n ω (τ p.1) p.2‖ ≤ ε / 2 := by
    refine (pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr fun p ↦ ?_
    exact (norm_le_pi_norm (E n ω (τ p.1)) p.2).trans (le_of_not_gt fun ht ↦
      h ⟨τ p.1, ⟨(τ p.1).2, NNReal.coe_le_coe.mpr (hτ _)⟩, ht⟩)
  exact (half_lt_self hε).not_ge (hω.trans hb)

variable [Nontrivial V] {G : SimpleGraph V} [G.LocallyFinite] [IsProbabilityMeasure P]
  {α : ℝ} {ϑ : V → ℝ}

/-- We check measurability on the clock space at any finite family of times,
for the transformed fluctuations and the centred local times. -/
theorem aemeasurable_fluctuation_samples (hconn : G.Connected) (hϑ : ∀ v, 0 < ϑ v)
    (hα : 1 < α) (ρ : V) (y : ℝ → V → ℝ)
    (χ : ℕ → G.Dart → ℕ → Ω → ℝ)
    (hind : ∀ n, iIndepFun (fun q : G.Dart × ℕ ↦ χ n q.1 q.2) P)
    (hlaw : ∀ n e k, HasLaw (χ n e k) (expMeasure 1) P) (τ : ι → ℝ≥0) :
    let g := neighborSet_nonempty_of_connected hconn
    let N := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)
    let r := fun n ↦ N n ^ ((α + 1) / 2)
    let x := fun n ω (t : ℝ) v ↦ localTime g (fun u ↦ u ^ α) (fun j ↦ N n * ϑ j)
      ρ (fun e k ↦ χ (n+1) e k ω) v (N n * t) / N n
    let Z := fun n ω t ↦ fluctuationDifference α (r n) ρ (x n ω t) ϑ
    (∀ n, AEMeasurable (fun ω (p : ι × V) ↦ Z n ω (τ p.1) p.2) P) ∧
      ∀ n, AEMeasurable (fun ω (p : ι × V) ↦
        r n * (x n ω (τ p.1) p.2 - y (τ p.1) p.2)) P := by
  intro g N r x Z
  obtain ⟨i, hi⟩ := Finite.exists_min ϑ
  have hx (n : ℕ) (t : ℝ) (v : V) : AEMeasurable (fun ω ↦ x n ω t v) P := by
    have hn : 0 < N n := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hc := mul_pos hn (hϑ i)
    have hmin (j : V) := mul_le_mul_of_nonneg_left (hi j) hn.le
    have hw (s : ℝ) (hs : N n * ϑ i ≤ s) := Real.rpow_pos_of_pos (hc.trans_le hs) α
    have hm : MonotoneOn (fun s ↦ s ^ α) (Ici (N n * ϑ i)) :=
      fun _ ha _ _ hab ↦ Real.rpow_le_rpow (hc.le.trans ha) hab (zero_le_one.trans hα.le)
    have hnn := (ae_clock_regular hconn P (χ (n+1)) (hind (n+1)) (hlaw (n+1))).mono
      fun _ h ↦ h.1
    exact (aemeasurable_localTime g ρ hw hm hmin (fun e k ↦ (hlaw (n+1) e k).aemeasurable)
      hnn v (aemeasurable_const (b := N n * t))).div_const (N n)
  constructor
  · intro n
    refine AEMeasurable.of_eval fun p ↦ ?_
    have hphi (v : V) : AEMeasurable (fun ω ↦ fluctuationPhi α (x n ω (τ p.1) v)) P :=
      ((hx n _ v).pow_const (1 - α)).div_const (α - 1)
    exact aemeasurable_const.mul
      ((((hphi p.2).sub (hphi ρ)).sub aemeasurable_const).add aemeasurable_const)
  · intro n
    exact AEMeasurable.of_eval fun p ↦
      aemeasurable_const.mul ((hx n (τ p.1) p.2).sub aemeasurable_const)

/-- At any finite family of times in [0,T], we transfer joint convergence in
distribution from the transformed fluctuations to the local time fluctuations. -/
theorem tendstoInDistribution_localTime_of_transformed
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    (hconn : G.Connected) (hϑ : ∀ v, 0 < ϑ v) (hα : 1 < α) (ρ : V)
    {y : ℝ → V → ℝ} (hy : Provider.IsOdeSolution ϑ α y)
    (χ : ℕ → G.Dart → ℕ → Ω → ℝ)
    (hind : ∀ n, iIndepFun (fun q : G.Dart × ℕ ↦ χ n q.1 q.2) P)
    (hlaw : ∀ n e k, HasLaw (χ n e k) (expMeasure 1) P)
    {T : ℝ≥0} (hT : 0 < T) {τ : ι → ℝ≥0} (hτ : ∀ i, τ i ≤ T)
    {U : Ω' → ι × V → ℝ} :
    let g := neighborSet_nonempty_of_connected hconn
    let N := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)
    let r := fun n ↦ N n ^ ((α + 1) / 2)
    let x := fun n ω (t : ℝ) v ↦ localTime g (fun u ↦ u ^ α) (fun j ↦ N n * ϑ j)
      ρ (fun e k ↦ χ (n+1) e k ω) v (N n * t) / N n
    let Z := fun n ω t ↦ fluctuationDifference α (r n) ρ (x n ω t) ϑ
    TendstoInDistribution (fun n ω (p : ι × V) ↦ Z n ω (τ p.1) p.2) atTop U
      (fun _ ↦ P) Q →
    TendstoInDistribution (fun n ω (p : ι × V) ↦ r n * (x n ω (τ p.1) p.2 - y (τ p.1) p.2))
      atTop (fun ω (p : ι × V) ↦ -(y (τ p.1) p.2 ^ α) *
        (U ω p - (∑ j, y (τ p.1) j ^ α * U ω (p.1, j)) / ∑ j, y (τ p.1) j ^ α))
      (fun _ ↦ P) Q := by
  intro g N r x Z hZ
  let F := fun (z : ι × V → ℝ) (p : ι × V) ↦ -(y (τ p.1) p.2 ^ α) *
    (z p - (∑ j, y (τ p.1) j ^ α * z (p.1, j)) / ∑ j, y (τ p.1) j ^ α)
  have hF : Continuous F := continuous_pi fun p ↦ continuous_const.mul
    ((continuous_apply p).sub ((continuous_finsetSum _ fun j _ ↦
      continuous_const.mul (continuous_apply (p.1, j))).div_const _))
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ (hZ.continuous_comp hF) ?_
    (aemeasurable_fluctuation_samples hconn hϑ hα ρ y χ hind hlaw τ).2
  let E := fun n ω t i ↦ r n * (x n ω t i - y t i) + y t i ^ α *
    (Z n ω t i - (∑ j, y t j ^ α * Z n ω t j) / ∑ j, y t j ^ α)
  have he : ∀ ε > (0 : ℝ), Tendsto
      (fun n ↦ P {ω | ∃ t ∈ Icc 0 (T : ℝ), ε < ‖E n ω t‖}) atTop (𝓝 0) :=
    fun ε hε ↦ (tendsto_measure_localTime_recovery hconn hϑ hα ρ hy.1 hy.2 P χ hind hlaw
      (NNReal.coe_pos.mpr hT) ε hε).comp (tendsto_add_atTop_nat 1)
  convert tendstoInMeasure_samples hτ E he using 1
  funext n ω p
  simp only [Pi.sub_apply, Function.comp_apply, F, neg_mul, sub_neg_eq_add, E]

end NonlinearVRJP
