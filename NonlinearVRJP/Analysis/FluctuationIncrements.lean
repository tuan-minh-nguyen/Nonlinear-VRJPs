/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.FluctuationRecovery
public import NonlinearVRJP.Analysis.MixedBracket
public import NonlinearVRJP.Analysis.RescaledOccupation
import NonlinearVRJP.Provider.LocalTimeLLN
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Increments of transformed local times and predictable covariations

For Theorem 1.3 in `paper/main.tex`, lines 2251–2268 and 2286–2292, we
bound the increments of the transformed local times on each compact
time interval. The rescaled local times have Lipschitz constant one.
On the same interval we bound the rate of each predictable covariation
independently of the scale.
-/

public section

open Set MeasureTheory

namespace NonlinearVRJP

private lemma abs_fluctuationPhi_sub_le {α a x y : ℝ} (hα : 1 < α)
    (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) :
    |fluctuationPhi α x - fluctuationPhi α y| ≤ a ^ (-α) * |x - y| := by
  have h (t : ℝ) (ht : t ∈ uIcc y x) : a ≤ t := (le_min hy hx).trans ht.1
  have hd (t : ℝ) (ht : t ∈ uIcc y x) :=
    (hasDerivAt_fluctuationPhi hα (ha.trans_le (h t ht))).hasDerivWithinAt (s := uIcc y x)
  have hb (t : ℝ) (ht : t ∈ uIcc y x) : ‖-(t ^ (-α))‖ ≤ a ^ (-α) := by
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (ha.le.trans (h t ht)) _)]
    exact Real.rpow_le_rpow_of_nonpos ha (h t ht) (neg_nonpos.mpr (zero_le_one.trans hα.le))
  simpa only [Real.norm_eq_abs] using (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb left_mem_uIcc right_mem_uIcc

variable {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
  {G : SimpleGraph V} [G.LocallyFinite] [DecidableRel G.Adj]
  {α T : ℝ} {ϑ : V → ℝ}

/-- A common constant controls both the transformed fluctuations, divided
by their scale, and the mixed bracket integrals on every regular path. -/
theorem exists_fluctuation_increment_bounds (hconn : G.Connected)
    (hϑ : ∀ v, 0 < ϑ v) (hα : 1 < α) (ρ : V) (hT : 0 < T) :
    ∃ K ≥ (0 : ℝ), ∀ (χ : G.Dart → ℕ → ℝ), (∀ e k, 0 ≤ χ e k) →
      (∀ e, ¬ BddAbove (Set.range fun m ↦ ∑ k ∈ Finset.range m, χ e k)) →
      ∀ n : ℝ, 0 < n → ∀ i j, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      let g := neighborSet_nonempty_of_connected hconn
      let ℓ := fun v ↦ n * ϑ v
      let x := fun u v ↦ localTime g (fun z ↦ z ^ α) ℓ ρ χ v (n * u) / n
      let X := fun u ↦ position g (fun z ↦ z ^ α) ℓ ρ χ (n * u)
      let r := n ^ ((α + 1) / 2)
      let Z := fun u ↦ fluctuationDifference α r ρ (x u) ϑ i
      let H := fun v ↦ ∫ u in (0 : ℝ)..v, mixedBracket G α i j ρ (X u) (x u)
      |H t - H s| ≤ K * (t - s) ∧ |Z t - Z s| ≤ K * r * (t - s) := by
  let F := fun z (q : V × V × V) ↦ mixedBracket G α q.1 q.2.1 ρ q.2.2 z
  have hF : ContinuousOn F (Icc ϑ (fun v ↦ ϑ v + T)) :=
    continuousOn_pi.mpr fun q z hz ↦
      (continuousAt_mixedBracket hconn α q.1 q.2.1 ρ q.2.2 z
        (fun v ↦ (hϑ v).trans_le (hz.1 v))).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  obtain ⟨p, hp⟩ := Finite.exists_min ϑ
  let B := ϑ p ^ (-α)
  have hB : 0 ≤ B := Real.rpow_nonneg (hϑ p).le _
  let K := max C (B + B)
  refine ⟨K, (add_nonneg hB hB).trans (le_max_right _ _), ?_⟩
  intro χ hχ hdiv n hn i j s t hs hst ht g ℓ x X r Z H
  obtain ⟨-, hx, -, hinc⟩ := Provider.rescaled_path_properties hconn hϑ hα ρ hχ hdiv hn T
  have hs' : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
  have ht' : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
  constructor
  · let f := mixedBracket G α i j ρ
    let b := fun k u ↦ (if X u = k then (1 : ℝ) else 0) * f k (x u)
    have hb (k : V) (_ : k ∈ Finset.univ) : IntervalIntegrable (b k) volume 0 T :=
      (rescaled_occupation hconn hϑ hα ρ hχ hdiv hn hT k
        (continuousAt_mixedBracket hconn α i j ρ k)).2.2
    have hi : IntervalIntegrable (fun u ↦ f (X u) (x u)) volume 0 T := by
      rw [show (fun u ↦ f (X u) (x u)) = ∑ k, b k by
        ext u
        simp [b, ite_mul]]
      exact IntervalIntegrable.sum Finset.univ hb
    have hu (v : ℝ) (hv : v ∈ Icc 0 T) :=
      hi.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hv))
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := s) (b := t) (f := fun u ↦ f (X u) (x u)) (C := K) (by
        rw [uIoc_of_le hst]
        intro u hu'
        have hx' := hx u ⟨hs.trans hu'.1.le, hu'.2.trans ht⟩
        have hm : x u ∈ Icc ϑ (fun v ↦ ϑ v + T) :=
          ⟨fun v ↦ (hx' v).1, fun v ↦ (hx' v).2⟩
        exact (norm_le_pi_norm (F (x u)) (i, j, X u)).trans
          ((hC _ hm).trans (le_max_left _ _)))
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst),
      ← intervalIntegral.integral_interval_sub_left (hu t ht') (hu s hs')] at h
    exact h
  · have hf (v : V) : |fluctuationPhi α (x t v) - fluctuationPhi α (x s v)| ≤ B * (t - s) := by
      have hv := hinc s hs' t ht' hst v
      refine (abs_fluctuationPhi_sub_le hα (hϑ p) ((hp v).trans (hx t ht' v).1)
        ((hp v).trans (hx s hs' v).1)).trans (mul_le_mul_of_nonneg_left ?_ hB)
      rw [abs_of_nonneg hv.1]
      exact hv.2
    have hr : 0 < r := Real.rpow_pos_of_pos hn _
    rw [show Z t - Z s = r * ((fluctuationPhi α (x t i) - fluctuationPhi α (x s i)) -
        (fluctuationPhi α (x t ρ) - fluctuationPhi α (x s ρ))) by
          unfold Z fluctuationDifference
          ring, abs_mul, abs_of_pos hr, mul_comm K, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ((add_le_add (hf i) (hf ρ)).trans ?_)) hr.le
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hst)

end NonlinearVRJP
