/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.FluctuationBracket
public import NonlinearVRJP.Limit.Recovery
public import NonlinearVRJP.Limit.Completion
public import NonlinearVRJP.Limit.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring

/-!
# Finite-dimensional convergence of the rescaled local times

For Theorem 1.3 (`paper/main.tex`, lines 159–166 and 2251–2307), we construct
the limiting Gaussian law for any finite family of observation times and
prove convergence in distribution of the local time fluctuations. We index
the positive integer scales by n + 1. We do not assume independence across
different scales or nonsingularity of the covariance matrix.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

/-- Exchanging the two endpoints preserves the effective resistance. -/
theorem effectiveResistance_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℝ) (i j : V) :
    effectiveResistance G r i j = effectiveResistance G r j i := by
  simp only [effectiveResistance, Poisson.phiAt]
  ring

variable {V Ω : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
  {G : SimpleGraph V} [G.LocallyFinite] [DecidableRel G.Adj]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : ℝ} {ϑ : V → ℝ}

/-- We construct the joint Gaussian law for the observations at all the
times τ and all the vertices. We prove convergence both before and after
subtracting the weighted average in line 166. -/
theorem exists_gaussian_limit_localTime_samples {ι : Type*} [Fintype ι]
    (hconn : G.Connected) (hϑ : ∀ v, 0 < ϑ v)
    (hα : 1 < α) (ρ : V) {y : ℝ → V → ℝ} (hy : Provider.IsOdeSolution ϑ α y)
    (χ : ℕ → G.Dart → ℕ → Ω → ℝ)
    (hind : ∀ n, iIndepFun (fun q : G.Dart × ℕ ↦ χ n q.1 q.2) P)
    (hlaw : ∀ n e k, HasLaw (χ n e k) (expMeasure 1) P)
    {T : ℝ≥0} (hT : 0 < T) {τ : ι → ℝ≥0} (hτ : ∀ i, τ i ≤ T) :
    let g := neighborSet_nonempty_of_connected hconn
    let N := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)
    let r := fun n ↦ N n ^ ((α + 1) / 2)
    let x := fun n ω (t : ℝ) v ↦ localTime g (fun u ↦ u ^ α) (fun j ↦ N n * ϑ j)
      ρ (fun e k ↦ χ (n+1) e k ω) v (N n * t) / N n
    let Z := fun n ω t ↦ fluctuationDifference α (r n) ρ (x n ω t) ϑ
    let R := fun s ↦ effectiveResistance G (fun v ↦ y s v ^ α)
    ∃ Q : Measure (ι × V → ℝ), ∃ _ : IsProbabilityMeasure Q, HasGaussianLaw id Q ∧
      (∀ p, (∫ z, z p ∂Q) = 0) ∧
      (∀ p q, (∫ z, z p * z q ∂Q) = ∫ s in (0 : ℝ)..(min (τ p.1) (τ q.1) : ℝ≥0),
        (R s p.2 ρ + R s q.2 ρ - R s p.2 q.2) / ∑ v, y s v ^ α) ∧
      TendstoInDistribution (fun n ω (p : ι × V) ↦ Z n ω (τ p.1) p.2)
        atTop id (fun _ ↦ P) Q ∧
      TendstoInDistribution
        (fun n ω (p : ι × V) ↦ r n * (x n ω (τ p.1) p.2 - y (τ p.1) p.2)) atTop
        (fun z (p : ι × V) ↦ -(y (τ p.1) p.2 ^ α) *
          (z p - (∑ j, y (τ p.1) j ^ α * z (p.1, j)) / ∑ j, y (τ p.1) j ^ α))
        (fun _ ↦ P) Q := by
  intro g N r x Z R
  let χ' : ℕ → G.Dart → ℕ → NullMeasurableSpace Ω P → ℝ := χ
  have hc (n : ℕ) := clock_law_completion (hind n) (fun q ↦ hlaw n q.1 q.2)
  have hi (n : ℕ) : iIndepFun (fun q : G.Dart × ℕ ↦ χ' n q.1 q.2) P.completion := (hc n).1
  have hl (n : ℕ) (e : G.Dart) (k : ℕ) : HasLaw (χ' n e k) (expMeasure 1) P.completion :=
    (hc n).2 (e, k)
  obtain ⟨𝒢, M, H, hm, hh, ⟨C, hC, he⟩, ⟨K, hK, hb⟩, hlim⟩ :=
    exists_martingales_tendsto_covariation hconn hϑ hα ρ hy χ' hi hl
      (show 0 < (T : ℝ) from hT)
  have hr (n : ℕ) : 0 < r n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) _
  have hr' : Tendsto r atTop atTop :=
    (tendsto_rpow_atTop (half_pos (add_pos (zero_lt_one.trans hα) zero_lt_one))).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  let u := fun p : ι × V ↦ τ p.1
  let B := fun (p q : ι × V) (t : ℝ≥0) ↦ ∫ s in (0 : ℝ)..(t : ℝ),
    (R s p.2 ρ + R s q.2 ρ - R s p.2 q.2) / ∑ v, y s v ^ α
  have hsymm (p q : ι × V) : B p q (min (u p) (u q)) = B q p (min (u q) (u p)) := by
    unfold B
    rw [min_comm]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    rw [add_comm (R s p.2 ρ), show R s p.2 q.2 = R s q.2 p.2 from
      effectiveResistance_comm _ _ _ _]
  let X := fun n (ω : NullMeasurableSpace Ω P) (p : ι × V) ↦ M n p.2 (u p) ω
  let Y := fun n (ω : NullMeasurableSpace Ω P) (p : ι × V) ↦ Z n ω (u p) p.2
  have hX (n : ℕ) : AEMeasurable (X n) P.completion :=
    (Measurable.of_eval fun p : ι × V ↦
      (((hm n p.2).1.stronglyAdapted (u p)).mono ((𝒢 n).le _)).measurable).aemeasurable
  have hY : ∀ n, AEMeasurable (Y n) P.completion :=
    (aemeasurable_fluctuation_samples hconn hϑ hα ρ y χ' hi hl τ).1
  have hdiff : TendstoInMeasure P.completion (Y - X) atTop 0 := by
    refine tendstoInMeasure_sub_of_uniform_error (b := fun n ↦ C / r n) ?_
      (fun n ↦ (div_pos hC (hr n)).le) (tendsto_const_nhds.div_atTop hr')
    exact he.mono fun ω h n p ↦ (h n p.2 (u p) (hτ p.1)).1
  have hchar := tendsto_stopped_martingale_charFun (T := T) (τ := u) (𝒢 := 𝒢)
    (M := fun n (p : ι × V) ↦ M n p.2) (H := fun n p q ↦ H n p.2 q.2) (R := B)
    (fun n p ↦ (hm n p.2).1) (fun n p ↦ (hm n p.2).2.1)
    (fun n p ↦ (hm n p.2).2.2.mono fun _ h ↦ h.1) (fun n p q ↦ (hh n p.2 q.2).2.2)
    hr hr' hK (hb.mono fun _ h n p q ↦ h n p.2 q.2) (fun p q ↦ hlim p.2 q.2)
    (fun p ↦ hτ p.1)
  obtain ⟨Q, hQ, hg, hz, hcov, hd⟩ := exists_gaussian_limit_of_approximation
    (R := fun p q ↦ B p q (min (u p) (u q))) hX hY hdiff hsymm hchar
  have hd' := tendstoInDistribution_of_completion (P := P)
    (fun n ω (p : ι × V) ↦ Z n ω (τ p.1) p.2) hd
  exact ⟨Q, hQ, hg, hz, hcov, hd', tendstoInDistribution_localTime_of_transformed
    hconn hϑ hα ρ hy χ hind hlaw hT hτ hd'⟩

end NonlinearVRJP
