/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.QuantitativeIntegralRescaled
public import NonlinearVRJP.Construction.ClockLaw
import NonlinearVRJP.Poisson.CompactMoments
import NonlinearVRJP.Provider.LocalTimeLLN
import Mathlib.Topology.TietzeExtension

/-!
# Measurability of the averaging integral in Lemma 6.1

In `paper/main.tex`, lines 2202–2208, the observable is continuously
differentiable in a neighbourhood of the compact set of rescaled local times.
Using the Tietze extension theorem, we extend the centred observable continuously
from this set. We then integrate it along the path up to the prescribed time.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace NonlinearVRJP

variable {V Ω : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [G.LocallyFinite]
  {ϑ : V → ℝ} {T α : ℝ} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem exists_continuous_centred_extension (hϑ : ∀ v, 0 < ϑ v)
    (α : ℝ) (f : V → (V → ℝ) → ℝ)
    (hf : ∀ i z, z ∈ {z : V → ℝ | ϑ ≤ z ∧ ∑ v, z v ≤ ∑ v, ϑ v + T} →
      ContDiffAt ℝ 1 (f i) z) :
    ∀ k, ∃ F : (V → ℝ) → ℝ, Continuous F ∧
      ∀ z ∈ {z : V → ℝ | ϑ ≤ z ∧ ∑ v, z v ≤ ∑ v, ϑ v + T},
        F z = f k z - ∑ i, (z i ^ α / ∑ v, z v ^ α) * f i z := by
  intro k
  let K := {z : V → ℝ | ϑ ≤ z ∧ ∑ v, z v ≤ ∑ v, ϑ v + T}
  let H := fun z : V → ℝ ↦ f k z - ∑ i, (z i ^ α / ∑ v, z v ^ α) * f i z
  have hH : ContinuousOn H K := by
    have hp (z : V → ℝ) (hz : z ∈ K) (v : V) : 0 < z v := (hϑ v).trans_le (hz.1 v)
    have hc (v : V) : ContinuousOn (fun z ↦ z v ^ α) K :=
      (continuous_apply v).continuousOn.rpow_const fun z hz ↦ Or.inl (hp z hz v).ne'
    have hd (z : V → ℝ) (hz : z ∈ K) : ∑ v, z v ^ α ≠ 0 :=
      (Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (hp z hz i) α) Finset.univ_nonempty).ne'
    have hfc (i : V) : ContinuousOn (f i) K := fun z hz ↦
      (hf i z hz).continuousAt.continuousWithinAt
    exact (hfc k).sub (continuousOn_finsetSum _ fun i _ ↦
      ((hc i).div (continuousOn_finsetSum _ fun v _ ↦ hc v) hd).mul (hfc i))
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq (isCompact_rescaled_region ϑ T).isClosed
    ⟨K.domRestrict H, continuousOn_iff_continuous_domRestrict.mp hH⟩
  exact ⟨F, F.continuous, fun z hz ↦ DFunLike.congr_fun hF ⟨z, hz⟩⟩

/-- In Lemma 6.1 we have measurability, up to a null set, of the centred
occupation integral at each time in `[0,T]`. -/
theorem aemeasurable_rescaled_average (hconn : G.Connected) (hϑ : ∀ v, 0 < ϑ v)
    (hα : 1 < α) (ρ : V) (hT : 0 < T) (f : V → (V → ℝ) → ℝ)
    (hf : ∀ i z, z ∈ {z : V → ℝ | ϑ ≤ z ∧ ∑ v, z v ≤ ∑ v, ϑ v + T} →
      ContDiffAt ℝ 1 (f i) z)
    (n : ℝ) (hn : 0 < n) (χ : G.Dart → ℕ → Ω → ℝ)
    (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) (t : ℝ) (ht : t ∈ Icc 0 T) :
    let g := neighborSet_nonempty_of_connected hconn
    let ℓ := fun i ↦ n * ϑ i
    let Y := fun ω e k ↦ χ e k ω
    let x := fun ω s v ↦ localTime g (fun u ↦ u ^ α) ℓ ρ (Y ω) v (n * s) / n
    let X := fun ω s ↦ position g (fun u ↦ u ^ α) ℓ ρ (Y ω) (n * s)
    AEMeasurable (fun ω ↦ ∫ s in (0 : ℝ)..t, f (X ω s) (x ω s) -
      ∑ i, (x ω s i ^ α / ∑ v, x ω s v ^ α) * f i (x ω s)) P := by
  intro g ℓ Y x X
  let w := fun u : ℝ ↦ u ^ α
  obtain ⟨j, hj⟩ := Finite.exists_min ℓ
  have hp : 0 < ℓ j := mul_pos hn (hϑ j)
  have hw (u : ℝ) (hu : ℓ j ≤ u) : 0 < w u := Real.rpow_pos_of_pos (hp.trans_le hu) α
  have hm : MonotoneOn w (Ici (ℓ j)) :=
    fun _ hu _ _ huv ↦ Real.rpow_le_rpow (hp.le.trans hu) huv (zero_le_one.trans hα.le)
  choose F hF hFeq using exists_continuous_centred_extension hϑ α f hf
  let H := fun k (z : V → ℝ) ↦ F k (fun v ↦ z v / n)
  let I := fun ω s ↦ H (position g w ℓ ρ (Y ω) s) (fun v ↦ localTime g w ℓ ρ (Y ω) v s)
  have hreg := ae_clock_regular hconn P χ hind hlaw
  have hd := ae_tendsto_skeleton_time_of_finite hconn hw hm hj ρ P χ hind hlaw
  have hdiv : Continuous (fun z : V → ℝ ↦ fun i ↦ z i / n) := by fun_prop
  have hI : AEMeasurable (fun ω ↦ ∫ s in (0 : ℝ)..(n * t), I ω s) P :=
    aemeasurable_integral_position_localTime g ρ hw hm hj
      (fun e k ↦ (hlaw e k).aemeasurable) (hreg.mono fun _ h ↦ h.1) hd
      (s := fun _ ↦ n * t) aemeasurable_const (Filter.Eventually.of_forall fun _ ↦
        mul_nonneg hn.le ht.1) (F := H) (fun k ↦
        ((hF k).comp hdiv).continuousOn)
  refine (hI.const_mul (n⁻¹)).congr ?_
  filter_upwards [hreg] with ω hω
  obtain ⟨-, hbox, hsum, -⟩ := Provider.rescaled_path_properties hconn hϑ hα ρ hω.1 hω.2 hn T
  have hchange := intervalIntegral.integral_comp_mul_left (I ω) (a := 0) (b := t) hn.ne'
  rw [mul_zero, smul_eq_mul] at hchange
  rw [← hchange]
  refine intervalIntegral.integral_congr (fun s hs ↦ ?_)
  have hsT : s ∈ Icc 0 T := by
    rw [← uIcc_of_le hT.le]
    exact uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht) hs
  exact hFeq (X ω s) (x ω s) ⟨fun i ↦ (hbox s hsT i).1,
    (hsum s hsT).le.trans (add_le_add le_rfl hsT.2)⟩

end NonlinearVRJP
