/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.Martingale
public import NonlinearVRJP.Poisson.JumpFiltration

/-!
# Conditional jump estimates in the martingale filtration

For condition (v) in Proposition 4.1 (`paper/main.tex`, lines 646–650),
we verify the estimates of Propositions 5.5 and 5.7 (lines 1254–1266 and
1575–1586) for stopping times with values in the extended nonnegative
half-line. We prove adaptedness and almost sure continuity of each bound.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter SimpleGraph
open scoped NNReal MeasureTheory.Filtration

namespace NonlinearVRJP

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

include hw hm hc hind hlaw

omit [DecidableRel G.Adj] in
/-- The local times are measurable at each nonnegative time in the
completed right-continuous filtration of the position. -/
theorem measurable_localTime_right (v : V) (t : ℝ≥0) :
    Measurable[ℱ t] (fun ω ↦ L ω v t) := by
  have hX := measurable_position_history_finite hconn hw hm hc ρ χ hind hlaw
  have h : AEStronglyMeasurable[positionFiltration P X hX t] (fun ω ↦ L ω v t) P :=
    aestronglyMeasurable_localTime_of_observation hconn hw hm hc ρ χ hind hlaw
      (Set.finite_range fun u ↦ G.degree u).bddAbove (Set.finite_range ℓ).bddAbove v t.2
      (fun u hu ↦ measurableSet_positionFiltration P X hX ⟨hu.1.le, hu.2.le⟩ v)
  intro A hA
  apply (positionFiltration P X hX).le_rightCont t
  refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P)
    (h.stronglyMeasurable_mk.measurable hA) ?_
  filter_upwards [h.ae_eq_mk] with ω hω
  exact iff_of_eq (congrArg (fun x ↦ x ∈ A) hω)

include hC

omit [DecidableRel G.Adj] in
/-- The reinforcement at each vertex is adapted, even if w is only
assumed continuous on the range of local times. -/
theorem measurable_weight_right (v : V) (t : ℝ≥0) :
    Measurable[ℱ t] (fun ω ↦ w (L ω v t)) := by
  have h := measurable_localTime_right hconn hw hm hc ρ χ hind hlaw v t
  have h' : Continuous (fun x ↦ w (max c x)) :=
    hC.continuousOn.comp_continuous (continuous_const.max continuous_id) (fun _ ↦ le_max_left _ _)
  intro A hA
  refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (h'.measurable.comp h hA) ?_
  filter_upwards [ae_clock_regular hconn P χ hind hlaw] with ω hω
  have he : c ≤ L ω v t := (hc v).trans (localTime_mem_Icc hw hc hω.1 v t.2).1
  exact iff_of_eq (congrArg (fun x ↦ w x ∈ A) (max_eq_right he).symm)

omit [DecidableRel G.Adj] in
/-- For each pair the two conditional bounds are nonnegative adapted
processes with almost surely continuous paths. -/
theorem adapted_jump_bounds (i j : V) :
    let R := fun (v : V) (t : ℝ≥0) ω ↦ w (L ω v t)
    let J := fun t ω ↦ (1 / (R i t ω * R j t ω)) ^ 2
    let K := fun t ω ↦ (2 / (w c * min (R i t ω) (R j t ω))) ^ 2
    StronglyAdapted ℱ J ∧ StronglyAdapted ℱ K ∧
      (∀ t ω, 0 ≤ J t ω ∧ 0 ≤ K t ω) ∧
      ∀ᵐ ω ∂P, Continuous (fun t ↦ J t ω) ∧ Continuous (fun t ↦ K t ω) := by
  intro R J K
  have hr (v : V) (t : ℝ≥0) : Measurable[ℱ t] (R v t) :=
    measurable_weight_right hconn hw hm hc hC ρ χ hind hlaw v t
  refine ⟨fun t ↦ ((measurable_const.div ((hr i t).mul (hr j t))).pow_const 2).stronglyMeasurable,
    fun t ↦ ((measurable_const.div (measurable_const.mul ((hr i t).min
      (hr j t)))).pow_const 2).stronglyMeasurable,
    fun t ω ↦ ⟨sq_nonneg _, sq_nonneg _⟩, ?_⟩
  filter_upwards [ae_clock_regular hconn P χ hind hlaw] with ω hω
  have hlo (v : V) (t : ℝ≥0) : c ≤ L ω v t :=
    (hc v).trans (localTime_mem_Icc hw hc hω.1 v t.2).1
  have hp (v : V) (t : ℝ≥0) : 0 < R v t ω := hw _ (hlo v t)
  have hcont (v : V) : Continuous (fun t ↦ R v t ω) :=
    hC.continuousOn.comp_continuous
      ((lipschitzWith_localTime hw hc hω.1 v).continuous.comp NNReal.continuous_coe) (hlo v)
  exact ⟨(continuous_const.div ((hcont i).mul (hcont j))
      (fun t ↦ (mul_pos (hp i t) (hp j t)).ne')).pow 2,
    (continuous_const.div (continuous_const.mul ((hcont i).min (hcont j)))
      (fun t ↦ (mul_pos (hw _ le_rfl) (lt_min (hp i t) (hp j t))).ne')).pow 2⟩

/-- At a stopping time T ≥ t in the filtration of Proposition 5.1(a),
the bounds for the two distances hold on the same probability space. -/
theorem condExp_sq_jumpAt_stoppingTime_right (i j : V) (t : ℝ≥0)
    {T : Ω → WithTop ℝ≥0} (hT : IsStoppingTime ℱ T)
    (hle : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ T ω) :
    let A := {ω | T ω < ⊤}
    let Z := P[A.indicator (fun x ↦ jumpAt (M x i j) ((T x).untopD 0 : ℝ≥0) ^ 2) | ℱ t]
    let p := P[A.indicator (fun _ ↦ (1 : ℝ)) | ℱ t]
    (G.Adj i j → ∀ᵐ ω ∂P, Z ω ≤ (1 / (w (L ω i t) * w (L ω j t))) ^ 2 * p ω) ∧
    (G.dist i j = 2 → ∀ᵐ ω ∂P, Z ω ≤
      (2 / (w c * min (w (L ω i t)) (w (L ω j t)))) ^ 2 * p ω) := by
  let U := fun ω ↦ WithTop.map NNReal.toReal (T ω)
  have hmU : Measurable U := by
    have hmap : Measurable (WithTop.map NNReal.toReal) :=
      WithTop.measurable_of_measurable_comp_coe NNReal.continuous_coe.measurable.withTop_coe
    exact hmap.comp (hT.measurable.mono hT.measurableSpace_le le_rfl)
  have hlU : ∀ᵐ ω ∂P, ((t : ℝ) : WithTop ℝ) ≤ U ω := by
    filter_upwards [hle] with ω hω
    exact WithTop.monotone_map_iff.mpr (show Monotone NNReal.toReal from fun _ _ h ↦ h) hω
  have ha : {ω | U ω < ⊤} = {ω | T ω < ⊤} := by
    ext ω
    simp [U, WithTop.lt_top_iff_ne_top]
  have hu (ω : Ω) : (U ω).untopD 0 = ((T ω).untopD 0 : ℝ≥0) := by
    dsimp [U]
    cases T ω <;> rfl
  have h (v : V) := (measurable_localTime_right hconn hw hm hc ρ χ hind hlaw v t).stronglyMeasurable
  constructor
  · intro hij
    simpa only [ha, hu] using! condExp_sq_jumpAt_le_of_adj hconn hw hm hc hC ρ χ hind hlaw
      hij t.2 hmU.aemeasurable hlU ((ℱ).le t) (h i).aestronglyMeasurable (h j).aestronglyMeasurable
  · intro hij
    simpa only [ha, hu] using! condExp_sq_jumpAt_le_of_dist_eq_two hconn hw hm hc hC ρ χ hind hlaw
      hij t.2 hmU.aemeasurable hlU ((ℱ).le t) (h i).aestronglyMeasurable (h j).aestronglyMeasurable

end NonlinearVRJP
