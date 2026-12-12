/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Gaussian finite-dimensional distributions of the limiting path

For Theorem 1.3 in `paper/main.tex`, lines 159–167 and 2286–2292,
we evaluate continuous paths at finitely many times. By uniqueness
of the limit in law, we identify the joint distribution, the means
and the covariances of these evaluations.
-/

public section

open MeasureTheory ProbabilityTheory Filter

namespace NonlinearVRJP

universe u

variable {V : Type*} [Fintype V]

section Samples

variable {I : Type u} [TopologicalSpace I]
  {Q : Measure C(I, V → ℝ)}

/-- We identify the joint Gaussian law on the path space by continuous
evaluation at all the observation times. -/
theorem gaussian_sample_of_path_limit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {Y : ℕ → Ω → C(I, V → ℝ)}
    (hlim : TendstoInDistribution Y atTop id (fun _ ↦ P) Q)
    {ι : Type*} [Fintype ι] (τ : ι → I) {R : ι × V → ι × V → ℝ}
    {L : Measure (ι × V → ℝ)} [IsProbabilityMeasure L]
    (hG : HasGaussianLaw id L) (hz : ∀ p, (∫ z, z p ∂L) = 0)
    (hc : ∀ p q, (∫ z, z p * z q ∂L) = R p q)
    (h : TendstoInDistribution (fun n ω (p : ι × V) ↦ Y n ω (τ p.1) p.2) atTop id (fun _ ↦ P) L) :
    let F := fun (z : C(I, V → ℝ)) (p : ι × V) ↦ z (τ p.1) p.2
    HasGaussianLaw F Q ∧ (∀ p, (∫ z, F z p ∂Q) = 0) ∧
      (∀ p q, (∫ z, F z p * F z q ∂Q) = R p q) := by
  intro F
  have hF : Continuous F := continuous_pi fun p ↦
    (continuous_apply p.2).comp (continuous_eval_const (τ p.1))
  have he : Q.map F = L.map id :=
    tendstoInDistribution_unique _ (hlim.continuous_comp hF) h
  have he' : Q.map F = L := he.trans Measure.map_id
  refine ⟨⟨hF.aemeasurable, by rw [he]; exact hG.isGaussian_map⟩, ?_, ?_⟩
  · intro p
    have hp := hz p
    rwa [← he', integral_map hF.aemeasurable (continuous_apply p).aestronglyMeasurable] at hp
  · intro p q
    have hpq := hc p q
    rwa [← he', integral_map hF.aemeasurable (by fun_prop)] at hpq

/-- We regard the finite sample as a family of vectors indexed by time.
The joint Gaussian property for every finite sample is precisely the
Gaussian process property for the evaluation maps. -/
theorem isGaussianProcess_of_gaussian_samples
    (h : ∀ (ι : Type u) [Fintype ι] (τ : ι → I),
      HasGaussianLaw (fun (z : C(I, V → ℝ)) (p : ι × V) ↦ z (τ p.1) p.2) Q) :
    IsGaussianProcess (fun t (z : C(I, V → ℝ)) ↦ z t) Q where
  hasGaussianLaw S := by
    let F : (S × V → ℝ) →L[ℝ] (S → V → ℝ) :=
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun v ↦ .proj (i, v)
    exact (h S (fun i ↦ i)).map_fun F

end Samples

/-- Pinning persists under convergence in law. The paths pinned for all
times form a closed set in the uniform topology. -/
theorem ae_pinned_of_path_limit {I Ω : Type*} [MetricSpace I] [CompactSpace I]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure C(I, V → ℝ)} [IsProbabilityMeasure Q] {Y : ℕ → Ω → C(I, V → ℝ)}
    (hlim : TendstoInDistribution Y atTop id (fun _ ↦ P) Q)
    (ρ : V) (hp : ∀ n, ∀ᵐ ω ∂P, ∀ t, Y n ω t ρ = 0) :
    ∀ᵐ z ∂Q, ∀ t, z t ρ = 0 := by
  let A := {z : C(I, V → ℝ) | ∀ t, z t ρ = 0}
  have hA : IsClosed A := by
    unfold A
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun t ↦ isClosed_eq
      ((continuous_apply ρ).comp (continuous_eval_const t)) continuous_const
  have hm (n : ℕ) : (P.map (Y n)) Aᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable (hlim.forall_aemeasurable n) hA.isOpen_compl.measurableSet]
    exact ae_iff.mp (hp n)
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim.tendsto hA.isOpen_compl
  change (Q.map id) Aᶜ ≤ atTop.liminf (fun n ↦ (P.map (Y n)) Aᶜ) at h
  simp only [Measure.map_id, hm, liminf_const] at h
  exact ae_iff.mpr (le_antisymm h bot_le)

end NonlinearVRJP
