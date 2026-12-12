/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.FluctuationPaths
public import NonlinearVRJP.Analysis.FluctuationTail
public import NonlinearVRJP.Analysis.RecoveryLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform recovery of local time fluctuations

We prove the convergence in probability in `paper/main.tex`, line 2306,
for the exponential clock construction. We first bound the transformed
fluctuations by the maximal inequality for the martingale and then apply
the quadratic estimate on bounded sets. We do not require a second
moment estimate for the supremum of the local time deviations.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

/-- The error in the weighted centring of the transformed fluctuations
tends to zero in probability, uniformly over the vertices and times in
the interval [0,T]. We allow arbitrary dependence between scales. -/
theorem tendsto_measure_localTime_recovery {V Ω : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected)
    {ϑ : V → ℝ} (hϑ : ∀ v, 0 < ϑ v) {α : ℝ} (hα : 1 < α) (ρ : V)
    {y : ℝ → V → ℝ} (hy₀ : y 0 = ϑ)
    (hy : ∀ t, 0 ≤ t → HasDerivWithinAt y
      (fun v ↦ y t v ^ α / ∑ u, y t u ^ α) (Ici 0) t)
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : ℕ → G.Dart → ℕ → Ω → ℝ)
    (hind : ∀ n, iIndepFun (fun q : G.Dart × ℕ ↦ χ n q.1 q.2) P)
    (hlaw : ∀ n e k, HasLaw (χ n e k) (expMeasure 1) P)
    {T : ℝ} (hT : 0 < T) (ε : ℝ) (hε : 0 < ε) :
    let g := neighborSet_nonempty_of_connected hconn
    let x := fun (n : ℕ) ω (t : ℝ) v ↦ localTime g (fun u ↦ u ^ α)
      (fun j ↦ (n : ℝ) * ϑ j) ρ (fun e k ↦ χ n e k ω) v (n * t) / n
    let r := fun n : ℕ ↦ (n : ℝ) ^ ((α + 1) / 2)
    let Z := fun n ω t ↦ fluctuationDifference α (r n) ρ (x n ω t) ϑ
    Tendsto (fun n : ℕ ↦ P {ω | ∃ t ∈ Icc 0 T, ε <
      ‖fun i ↦ r n * (x n ω t i - y t i) + y t i ^ α *
        (Z n ω t i - (∑ j, y t j ^ α * Z n ω t j) / ∑ j, y t j ^ α)‖}) atTop (𝓝 0) := by
  intro g x r Z
  have hr : Tendsto r atTop atTop :=
    (tendsto_rpow_atTop (half_pos (add_pos (zero_lt_one.trans hα) zero_lt_one))).comp
      tendsto_natCast_atTop_atTop
  obtain ⟨C, hC, hc⟩ := exists_measureReal_fluctuation_tail hconn hϑ hα hT.le ρ χ hind hlaw
  have hsol : Provider.IsOdeSolution ϑ α y := ⟨hy₀, hy⟩
  obtain ⟨_D, -, B, hB, hb⟩ :=
    ae_fluctuation_recovery_of_transformed hconn hϑ hα hsol ρ χ hind hlaw T
  refine tendsto_measure_recovery_error (Z := Z) (E := fun n ω t ↦
    ‖fun i ↦ r n * (x n ω t i - y t i) + y t i ^ α *
      (Z n ω t i - (∑ j, y t j ^ α * Z n ω t j) / ∑ j, y t j ^ α)‖)
    hC hB hr hc ?_ ε hε
  exact hb.mono fun _ h n hn t ht ↦ (h n hn t ht).2

end NonlinearVRJP
