/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.LocalTimeStability
public import NonlinearVRJP.Analysis.OccupationLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity

/-!
# Occupation integrals along the limiting ODE

For Theorem 1.3 (`paper/main.tex`, lines 2282–2286) we pass from the
uniform convergence of the local times to the convergence of additive
functionals. We need only continuity of the integrand in the local times
for this qualitative conclusion.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

variable {V : Type*} [Fintype V] [Nonempty V] {α T : ℝ} {ϑ : V → ℝ} {y : ℝ → V → ℝ}

private theorem ode_occupation (hϑ : ∀ i, 0 < ϑ i) (hy : Provider.IsOdeSolution ϑ α y)
    (i : V) :
    let p := fun t ↦ y t i ^ α / ∑ v, y t v ^ α
    ContinuousOn p (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, p t ∈ Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Icc 0 T, y t i - y 0 i = ∫ s in (0 : ℝ)..t, p s := by
  intro p
  have hpos (t : ℝ) (ht : 0 ≤ t) (k : V) := (hϑ k).trans_le (hy.ge hϑ t ht k)
  have hp (t : ℝ) (ht : 0 ≤ t) (k : V) := Real.rpow_pos_of_pos (hpos t ht k) α
  have hs (t : ℝ) (ht : 0 ≤ t) : 0 < ∑ k, y t k ^ α :=
    Finset.sum_pos (fun k _ ↦ hp t ht k) Finset.univ_nonempty
  have hc (k : V) : ContinuousOn (fun t ↦ y t k ^ α) (Icc 0 T) :=
    ((continuous_apply k).comp_continuousOn (hy.continuousOn.mono Icc_subset_Ici_self)).rpow_const
      fun t ht ↦ Or.inl (hpos t ht.1 k).ne'
  have hp' : ContinuousOn p (Icc 0 T) := (hc i).div
    (continuousOn_finsetSum _ fun k _ ↦ hc k) (fun t ht ↦ (hs t ht.1).ne')
  refine ⟨hp', fun t ht ↦ ⟨div_nonneg (hp t ht.1 i).le (hs t ht.1).le,
    (div_le_one (hs t ht.1)).mpr (Finset.single_le_sum (fun k _ ↦ (hp t ht.1 k).le)
      (Finset.mem_univ i))⟩, ?_⟩
  intro t ht
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
    ((continuous_apply i).comp_continuousOn (hy.continuousOn.mono Icc_subset_Ici_self))
  · exact fun u hu ↦ (hy.hasDerivWithinAt_coord hu.1.le i).mono
      (fun _ h ↦ hu.1.le.trans (le_of_lt h))
  · exact (hp'.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1

/-- If all local times are close to the ODE and we can integrate on
each set of occupation times, we can replace the observed value of f
by its weighted average along the ODE uniformly in time. -/
theorem exists_delta_occupation_average [DecidableEq V] (hϑ : ∀ i, 0 < ϑ i)
    (hy : Provider.IsOdeSolution ϑ α y) (hT : 0 < T) (f : V → (V → ℝ) → ℝ)
    (hf : ∀ i z, (∀ v, 0 < z v) → ContinuousAt (f i) z) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ (x : ℝ → V → ℝ) (X : ℝ → V),
    (∀ t ∈ Icc 0 T, ‖x t - y t‖ ≤ δ) →
    (∀ i, let b := fun t ↦ if X t = i then (1 : ℝ) else 0
      (∀ t ∈ Icc 0 T, x t i - x 0 i = ∫ s in (0 : ℝ)..t, b s) ∧
      IntervalIntegrable b volume 0 T ∧ IntervalIntegrable (fun s ↦ b s * f i (x s)) volume 0 T) →
    ∀ t ∈ Icc 0 T, |(∫ s in (0 : ℝ)..t, f (X s) (x s)) -
      ∫ s in (0 : ℝ)..t, ∑ i, (y s i ^ α / ∑ v, y s v ^ α) * f i (y s)| ≤ ε := by
  have hN : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let a := ε / Fintype.card V
  have ha : 0 < a := div_pos he hN
  let p (i : V) (t : ℝ) := y t i ^ α / ∑ v, y t v ^ α
  have hc := hy.continuousOn.mono (show Icc 0 T ⊆ Ici 0 from Icc_subset_Ici_self)
  have hfc (i : V) (t : ℝ) (ht : t ∈ Icc 0 T) : ContinuousAt (f i) (y t) :=
    hf i _ (fun k ↦ (hϑ k).trans_le (hy.ge hϑ t ht.1 k))
  have key (i : V) := exists_delta_weighted_occupation hT hc (hfc i)
    (ode_occupation (T := T) hϑ hy i).1 (ode_occupation hϑ hy i).2.1
    (ode_occupation hϑ hy i).2.2 ha
  choose d hd hbound using key
  obtain ⟨j, hj⟩ := Finite.exists_min d
  refine ⟨d j, hd j, ?_⟩
  intro x X hx hocc t ht
  let b (i : V) (s : ℝ) := if X s = i then (1 : ℝ) else 0
  let u (i : V) (s : ℝ) := b i s * f i (x s)
  let v (i : V) (s : ℝ) := p i s * f i (y s)
  have hu (i : V) (_ : i ∈ Finset.univ) : IntervalIntegrable (u i) volume 0 t :=
    (hocc i).2.2.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl ht.2)
  have hv (i : V) (_ : i ∈ Finset.univ) : IntervalIntegrable (v i) volume 0 t := by
    have hf' : ContinuousOn (fun s ↦ f i (y s)) (Icc 0 T) :=
      fun s hs ↦ (hfc i s hs).comp_continuousWithinAt (hc s hs)
    exact (((ode_occupation (T := T) hϑ hy i).1.mul hf').mono
      (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have heq : (fun s ↦ f (X s) (x s)) = fun s ↦ ∑ i, u i s := by
    ext s
    simp [u, b, ite_mul]
  rw [heq, intervalIntegral.integral_finsetSum hu, intervalIntegral.integral_finsetSum hv,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : V, a := by
      refine Finset.sum_le_sum fun i _ ↦ hbound i x (b i)
        (fun s hs ↦ (hx s hs).trans (hj i)) ?_ (hocc i).1 (hocc i).2.1 (hocc i).2.2 t ht
      intro s _
      unfold b
      split <;> simp
    _ = ε := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, a,
        mul_div_cancel₀ _ hN.ne']

end NonlinearVRJP
