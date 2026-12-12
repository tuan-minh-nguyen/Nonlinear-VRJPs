/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.JumpStopping
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import NonlinearVRJP.Poisson.PairLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The adapted process of finite variation

For Propositions 5.5 and 5.7 (`paper/main.tex`, lines 1106–1108,
1208–1246, 1421–1425 and 1530–1560), we recover the drift at each
time from Proposition 5.2. We prove continuity and bounded variation
on every compact time interval on one event of probability one.
-/

public section

open Finset Set MeasureTheory ProbabilityTheory Filter SimpleGraph
open scoped NNReal MeasureTheory.Filtration ENNReal

namespace NonlinearVRJP

open Poisson

private lemma continuousOn_integral_from {a : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t, a ≤ t → IntervalIntegrable f volume a t) :
    ContinuousOn (fun s ↦ ∫ u in a..s, f u) (Ici a) := by
  intro s hs
  obtain ⟨t, ht⟩ := exists_gt s
  have h := intervalIntegral.continuousOn_primitive_interval'
    (hf t (le_trans hs ht.le)) left_mem_uIcc
  rw [uIcc_of_le (le_trans hs ht.le)] at h
  exact (h s ⟨hs, ht.le⟩).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin (Ici a) (Iic_mem_nhds ht))

private lemma boundedVariationOn_integral_Icc {f : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → IntervalIntegrable f volume 0 t) (t : ℝ≥0) :
    BoundedVariationOn (fun s : ℝ≥0 ↦ ∫ u in (0 : ℝ)..(s : ℝ), f u) (Icc 0 t) := by
  refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r :=
    ∫ u in (0 : ℝ)..(t : ℝ), |f u|)))
  apply iSup_le
  rintro ⟨n, ⟨u, hu, hmem⟩⟩
  have hi (i) := hf (u i) (u i).2
  simp only [edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  let F (i : ℕ) := ∫ x in (0 : ℝ)..(u i : ℝ), |f x|
  calc
    _ ≤ ∑ i ∈ range n, (F (i+1) - F i) := by
      refine sum_le_sum fun i _ ↦ ?_
      unfold F
      rw [intervalIntegral.integral_interval_sub_left (hi (i+1)) (hi i),
        intervalIntegral.integral_interval_sub_left (hi (i+1)).abs (hi i).abs]
      exact intervalIntegral.abs_integral_le_integral_abs (show (u i : ℝ) ≤ u (i+1) from
        hu (Nat.le_succ i))
    _ = F n - F 0 := sum_range_sub F n
    _ ≤ F n := sub_le_self _ (intervalIntegral.integral_nonneg (u 0).2 (fun _ _ ↦ abs_nonneg _))
    _ ≤ _ := intervalIntegral.integral_mono_interval le_rfl (u n).2
      (show (u n : ℝ) ≤ t from (hmem n).2)
      (Eventually.of_forall fun x ↦ abs_nonneg _) (hf t t.2).abs

variable {Ω V : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
  [Nontrivial V] [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [G.LocallyFinite] [DecidableRel G.Adj]
  {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t)
  (hm : MonotoneOn w (Ici c)) (hc : ∀ v, c ≤ ℓ v) (hC : ContDiffOn ℝ 1 w (Ici c))
  (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "Y" => (fun ω e k ↦ χ e k ω)
local notation "X" => (fun ω ↦ position g w ℓ ρ (Y ω))
local notation "M" => (fun ω ↦ compensatedPhi g c w ℓ ρ (Y ω))
local notation "L" => (fun ω ↦ localTime g w ℓ ρ (Y ω))
local notation "ℱ" => (positionFiltration P X
  (measurable_position_history_finite hconn hw hm hc ρ χ hind hlaw))₊
local notation "D" => (fun ω ↦ phiDrift g c w ℓ ρ (Y ω))

include hw hm hc hC hind hlaw

omit [MeasurableSpace V] [MeasurableSingletonClass V] [P.IsComplete] in
/-- On each compact interval the variation is bounded by the integral
of the absolute value of the local time derivative. -/
theorem ae_phiDrift_paths (i j : V) :
    ∀ᵐ ω ∂P, D ω i j 0 = 0 ∧ Continuous (fun t : ℝ≥0 ↦ D ω i j t) ∧
      ∀ t : ℝ≥0, BoundedVariationOn (fun s : ℝ≥0 ↦ D ω i j s) (Icc 0 t) := by
  filter_upwards [ae_clock_regular hconn P χ hind hlaw,
    ae_tendsto_skeleton_time_of_finite hconn hw hm hc ρ P χ hind hlaw] with ω hω hd
  have hf (t : ℝ) (ht : 0 ≤ t) := intervalIntegrable_phiPartial hconn hw hc hω.1 hC hd i j ht
  exact ⟨by simp [phiDrift], (continuousOn_integral_from hf).comp_continuous
    NNReal.continuous_coe (fun t ↦ t.2), boundedVariationOn_integral_Icc hf⟩

/-- Using the decomposition of Proposition 5.2 we express the drift
in terms of the position, the local times and the martingale at t. -/
theorem stronglyAdapted_phiDrift (i j : V) :
    StronglyAdapted ℱ (fun t ω ↦ D ω i j t) := by
  intro t
  have hX := measurable_position_history_finite hconn hw hm hc ρ χ hind hlaw
  have hx (k : V) : MeasurableSet[ℱ t] {ω | X ω t = k} :=
    (positionFiltration P X hX).le_rightCont t _
      (measurableSet_positionFiltration P X hX ⟨t.2, le_rfl⟩ k)
  let Z := fun ω v ↦ L ω v t
  have hZ : Measurable[ℱ t] Z := by
    have h (v : V) := measurable_localTime_right hconn hw hm hc ρ χ hind hlaw v t
    let : MeasurableSpace Ω := ℱ t
    exact Measurable.of_eval h
  let C := fun z : V → ℝ ↦ fun v ↦ max (ℓ v) (z v)
  have hC' : Continuous C := continuous_pi fun v ↦ continuous_const.max (continuous_apply v)
  let H := fun k (z : V → ℝ) ↦ phiAt G (fun v ↦ w (C z v)) i j k
  have hH (k : V) : Continuous (H k) :=
    (contDiffOn_phiAt hconn hw hC i j k).continuousOn.comp_continuous hC'
      (fun z v ↦ (hc v).trans (le_max_left _ _))
  let F := fun ω ↦ ∑ k, {x | X x t = k}.indicator (fun x ↦ H k (Z x)) ω
  have hF : Measurable[ℱ t] F := by
    let : MeasurableSpace Ω := ℱ t
    exact Finset.measurable_fun_sum _ fun k _ ↦
      ((hH k).measurable.comp hZ).indicator (hx k)
  let R := fun k (z : V → ℝ) ↦ ∫ u in ℓ k..C z k, (w u)⁻¹
  have hR (k : V) : Continuous (R k) := by
    have ha := hC.continuousOn.inv₀ fun x hx ↦ (hw x hx).ne'
    refine (continuousOn_integral_from (f := fun u ↦ (w u)⁻¹) (a := ℓ k) ?_).comp_continuous
      ((continuous_apply k).comp hC') (fun _ ↦ le_max_left _ _)
    intro u hu
    exact (ha.mono fun s (hs : s ∈ Icc (ℓ k) u) ↦ (hc k).trans hs.1).intervalIntegrable_of_Icc hu
  have hM := (martingale_compensatedPhi_bracket hconn hw hm hc hC ρ χ hind hlaw i j).2.2.1
  have hmeas : Measurable[ℱ t] (fun ω ↦ F ω - phiAt G (fun v ↦ w (ℓ v)) i j ρ -
      M ω i j t - (R i (Z ω) - R j (Z ω))) := by
    let : MeasurableSpace Ω := ℱ t
    exact ((hF.sub measurable_const).sub (hM.stronglyMeasurable t).measurable).sub
      (((hR i).measurable.comp hZ).sub ((hR j).measurable.comp hZ))
  apply Measurable.stronglyMeasurable
  intro A hA
  refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hmeas hA) ?_
  filter_upwards [ae_clock_regular hconn P χ hind hlaw,
    ae_reciprocalTime_sub_eq hconn hw hm hc hC ρ P χ hind hlaw] with ω hω he
  have hz : C (Z ω) = fun v ↦ L ω v t := by
    ext v
    exact max_eq_right (localTime_mem_Icc (hG := g) (ρ := ρ) hw hc hω.1 v t.2).1
  have he' := he.2 i j t t.2
  rw [reciprocalTime_sub] at he'
  apply iff_of_eq
  apply congrArg (fun y ↦ y ∈ A)
  change D ω i j t = F ω - _ - _ - _
  simp [F, Set.indicator, H, R, hz]
  rw [he', sub_sub_cancel]

end NonlinearVRJP
