/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Limit.FluctuationModulus
public import NonlinearVRJP.Limit.PathLimit
public import NonlinearVRJP.Limit.PathGaussian
import NonlinearVRJP.Limit.VectorTight
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic.Linarith

/-!
# Gaussian limit of the transformed fluctuations in the uniform topology

For the limit in `paper/main.tex`, lines 159–166 and 2289–2292,
we prove tightness of the continuous paths of the transformed fluctuations
and identify every finite-dimensional distribution. We construct the
limiting probability measure on continuous path space.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

variable {V Ω : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
  {G : SimpleGraph V} [G.LocallyFinite] [DecidableRel G.Adj]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
  {α : ℝ} {ϑ : V → ℝ}

/-- We combine the maximal bound with the uniform modulus estimate at
the finitely many vertices. -/
theorem isTightMeasureSet_fluctuation_paths (hconn : G.Connected) (hϑ : ∀ v, 0 < ϑ v)
    (hα : 1 < α) (ρ : V) {y : ℝ → V → ℝ} (hy : Provider.IsOdeSolution ϑ α y)
    (χ : ℕ → G.Dart → ℕ → Ω → ℝ)
    (hind : ∀ n, iIndepFun (fun q : G.Dart × ℕ ↦ χ n q.1 q.2) P)
    (hlaw : ∀ n e k, HasLaw (χ n e k) (expMeasure 1) P)
    {T : ℝ≥0} (hT : 0 < T) {U : ℕ → Ω → C(Icc (0 : ℝ) (T : ℝ), V → ℝ)}
    (hu : ∀ n, Measurable (U n)) :
    let g := neighborSet_nonempty_of_connected hconn
    let N := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)
    let r := fun n ↦ N n ^ ((α + 1) / 2)
    let x := fun n ω (t : ℝ) v ↦ localTime g (fun u ↦ u ^ α) (fun j ↦ N n * ϑ j)
      ρ (fun e k ↦ χ (n+1) e k ω) v (N n * t) / N n
    let Z := fun n ω t ↦ fluctuationDifference α (r n) ρ (x n ω t) ϑ
    (∀ᵐ ω ∂P, ∀ n t, U n ω t = Z n ω t) →
    IsTightMeasureSet (range fun n ↦ P.map (U n)) := by
  intro g N r x Z he
  obtain ⟨C, hC, htail⟩ := exists_measureReal_fluctuation_tail hconn hϑ hα
    (show 0 ≤ (T : ℝ) from T.2) ρ χ hind hlaw
  have hr (n : ℕ) : 1 ≤ r n := Real.one_le_rpow (by simp [N]) (by linarith)
  refine isTightMeasureSet_vector_paths P U hu hr hC ?_
    (exists_fluctuation_modulus hconn hϑ hα ρ hy χ hind hlaw hT he)
  intro n i L hL
  refine le_trans (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_))
    (htail (n+1) (Nat.succ_pos n) i L hL)
  filter_upwards [he] with ω h
  rintro ⟨t, ht⟩
  rw [h n t] at ht
  exact ⟨t, t.2, ht⟩

/-- We prove the functional limit for the transformed differences.
The limiting process is centred, pinned at ρ at all times on one event
of probability one, and has the covariance in line 160. -/
theorem exists_gaussian_limit_transformed (hconn : G.Connected) (hϑ : ∀ v, 0 < ϑ v)
    (hα : 1 < α) (ρ : V) {y : ℝ → V → ℝ} (hy : Provider.IsOdeSolution ϑ α y)
    (χ : ℕ → G.Dart → ℕ → Ω → ℝ)
    (hind : ∀ n, iIndepFun (fun q : G.Dart × ℕ ↦ χ n q.1 q.2) P)
    (hlaw : ∀ n e k, HasLaw (χ n e k) (expMeasure 1) P)
    {T : ℝ≥0} (hT : 0 < T) {U : ℕ → Ω → C(Icc (0 : ℝ) (T : ℝ), V → ℝ)}
    (hu : ∀ n, Measurable (U n)) :
    let g := neighborSet_nonempty_of_connected hconn
    let N := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)
    let r := fun n ↦ N n ^ ((α + 1) / 2)
    let x := fun n ω (t : ℝ) v ↦ localTime g (fun u ↦ u ^ α) (fun j ↦ N n * ϑ j)
      ρ (fun e k ↦ χ (n+1) e k ω) v (N n * t) / N n
    let Z := fun n ω t ↦ fluctuationDifference α (r n) ρ (x n ω t) ϑ
    let R := fun s ↦ effectiveResistance G (fun v ↦ y s v ^ α)
    (∀ᵐ ω ∂P, ∀ n t, U n ω t = Z n ω t) →
    ∃ Q : Measure C(Icc (0 : ℝ) (T : ℝ), V → ℝ), ∃ _ : IsProbabilityMeasure Q,
      IsGaussianProcess (fun t (z : C(Icc (0 : ℝ) (T : ℝ), V → ℝ)) ↦ z t) Q ∧
      (∀ᵐ z ∂Q, ∀ t, z t ρ = 0) ∧
      (∀ t i, (∫ z, z t i ∂Q) = 0) ∧
      (∀ t u i j, (∫ z, z t i * z u j ∂Q) = ∫ s in (0 : ℝ)..min (t : ℝ) (u : ℝ),
        (R s i ρ + R s j ρ - R s i j) / ∑ v, y s v ^ α) ∧
      TendstoInDistribution U atTop id (fun _ ↦ P) Q := by
  intro g N r x Z R he
  let I := Icc (0 : ℝ) (T : ℝ)
  let B := fun (t u : I) (i j : V) ↦ ∫ s in (0 : ℝ)..min (t : ℝ) (u : ℝ),
    (R s i ρ + R s j ρ - R s i j) / ∑ v, y s v ^ α
  have hfin (ι : Type) [Fintype ι] (τ : ι → I) :
      ∃ L : Measure (ι × V → ℝ), ∃ _ : IsProbabilityMeasure L, HasGaussianLaw id L ∧
        (∀ p, (∫ z, z p ∂L) = 0) ∧
        (∀ p q, (∫ z, z p * z q ∂L) = B (τ p.1) (τ q.1) p.2 q.2) ∧
        TendstoInDistribution (fun n ω (p : ι × V) ↦ U n ω (τ p.1) p.2)
          atTop id (fun _ ↦ P) L := by
    let u := fun i ↦ (⟨τ i, (τ i).2.1⟩ : ℝ≥0)
    obtain ⟨L, hL, hG, hz, hc, hd, -⟩ := exists_gaussian_limit_localTime_samples
      hconn hϑ hα ρ hy χ hind hlaw hT (τ := u) (fun i ↦ (τ i).2.2)
    refine ⟨L, hL, hG, hz, hc, hd.congr (fun n ↦ ?_) EventuallyEq.rfl⟩
    filter_upwards [he] with ω h
    exact funext fun p ↦ congrFun (h n (τ p.1)).symm p.2
  have ht := isTightMeasureSet_fluctuation_paths hconn hϑ hα ρ hy χ hind hlaw hT hu he
  obtain ⟨Q, hQ, hlim⟩ := exists_path_limit_of_tight (fun n ↦ (hu n).aemeasurable) ht
    (fun ι _ τ ↦ by
      obtain ⟨L, hL, -, -, -, hd⟩ := hfin ι τ
      exact ⟨L, hL, hd⟩)
  have hsample (ι : Type) [Fintype ι] (τ : ι → I) :
      let F := fun (z : C(I, V → ℝ)) (p : ι × V) ↦ z (τ p.1) p.2
      HasGaussianLaw F Q ∧ (∀ p, (∫ z, F z p ∂Q) = 0) ∧
        ∀ p q, (∫ z, F z p * F z q ∂Q) = B (τ p.1) (τ q.1) p.2 q.2 := by
    obtain ⟨L, hL, hG, hz, hc, hd⟩ := hfin ι τ
    exact gaussian_sample_of_path_limit hlim τ (R := fun p q ↦ B (τ p.1) (τ q.1) p.2 q.2)
      hG hz hc hd
  refine ⟨Q, hQ, isGaussianProcess_of_gaussian_samples (fun ι _ τ ↦ (hsample ι τ).1),
    ae_pinned_of_path_limit hlim ρ (fun n ↦ ?_), ?_, ?_, hlim⟩
  · filter_upwards [he] with ω h
    intro t
    rw [h n t]
    simp [Z, fluctuationDifference]
  · exact fun t i ↦ (hsample Unit (fun _ ↦ t)).2.1 ((), i)
  · exact fun t u i j ↦ (hsample Bool (fun b ↦ if b then t else u)).2.2 (true, i) (false, j)

end NonlinearVRJP
