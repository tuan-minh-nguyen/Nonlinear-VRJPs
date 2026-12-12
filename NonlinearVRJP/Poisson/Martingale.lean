/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.PairCompensation
public import NonlinearVRJP.Construction.StoppedIncrements
public import NonlinearVRJP.Construction.ConditionalTransition
public import NonlinearVRJP.Construction.MartingaleRight
public import NonlinearVRJP.Poisson.BracketPredictable
public import NonlinearVRJP.Poisson.CompactMoments
public import NonlinearVRJP.Poisson.JumpMeasurability

/-!
# The martingale and its predictable quadratic variation

For Proposition 5.1(a) (`paper/main.tex`, lines 882–924), we work with the
explicit Poisson solution. We centre the two stopped increments on each
holding interval, remove the stopping, and pass to the right-continuous
filtration. We identify the predictable quadratic variation by the
martingale property of the compensated square (lines 606–607).
-/

public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace NonlinearVRJP

open scoped NNReal MeasureTheory.Filtration

open SimpleGraph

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
local notation "S" => (fun ω ↦ skeleton g w ℓ ρ (Y ω))
local notation "X" => (fun ω ↦ position g w ℓ ρ (Y ω))
local notation "Z" => (fun ω ↦ pairProcess g c w ℓ ρ (Y ω))

include hw hm hc hC hind hlaw

omit hC [DecidableEq V] [DecidableRel G.Adj] in
/-- On a finite graph the starting local times and degrees are bounded. -/
theorem measurable_position_history_finite (t : ℝ≥0) :
    Measurable (fun ω (u : Icc (0 : ℝ) t) ↦ X ω u.val) := by
  obtain ⟨I, hI⟩ := (Set.finite_range ℓ).bddAbove
  obtain ⟨d, hd⟩ := (Set.finite_range fun v ↦ G.degree v).bddAbove
  exact measurable_position_history hconn hw hm hc ρ χ hind hlaw (I := I) (d := d)
    (fun u ↦ hI (Set.mem_range_self u)) (fun u ↦ hd (Set.mem_range_self u)) t.2

/-- Both compensated processes are martingales for the completed natural filtration. -/
theorem martingale_pairProcess (i j : V) (sq : Bool)
    (hX : ∀ t : ℝ≥0, Measurable (fun ω (u : Icc (0 : ℝ) t) ↦ X ω u.val)) :
    Martingale (fun (t : ℝ≥0) ω ↦ Z ω i j sq t) (positionFiltration P X hX) P := by
  refine martingale_of_stopped_increments hX (τ := fun ω n ↦ (S ω n).time)
    («Z» := fun ω ↦ Z ω i j sq) (fun _ ↦ rfl) ?_ ?_ ?_ ?_
  · filter_upwards [ae_clock_regular hconn P χ hind hlaw,
      ae_tendsto_skeleton_time_of_finite hconn hw hm hc ρ P χ hind hlaw] with ω hω hd
    exact ⟨fun n ↦ monotone_skeleton_time hw hc hω.1 (Nat.zero_le n), hd⟩
  · intro t
    exact aestronglyMeasurable_pairProcess hconn hw hm hc hC ρ χ hind hlaw i j sq t.2
      (fun u hu v ↦ measurableSet_positionFiltration P X hX hu v)
  · exact fun T ↦ exists_bound_pairProcess hconn hw hc hC ρ χ hind hlaw i j sq T.2
  · intro s t hs hst A hA n
    exact integral_pairProcess_holding hconn hw hm hc hC ρ χ hind hlaw i j sq n hs hst hA

omit hw hm hc hC hind hlaw in
private lemma cadlag_nonneg {f : ℝ → ℝ} (hf : IsCadlag (fun t ↦ f (max t 0))) :
    IsCadlag (fun t : ℝ≥0 ↦ f t) := by
  have he : (fun t : ℝ≥0 ↦ f t) = (fun t ↦ f (max t 0)) ∘ (fun t : ℝ≥0 ↦ (t : ℝ)) :=
    funext fun t ↦ congrArg f (max_eq_left t.2).symm
  rw [he]
  constructor
  · intro t
    exact (hf.1 t).comp NNReal.continuous_coe.continuousWithinAt (fun _ h ↦ h)
  · intro t
    obtain ⟨l, hl⟩ := hf.2 t
    exact ⟨l, hl.comp (NNReal.continuous_coe.continuousWithinAt.tendsto_nhdsWithin
      (show MapsTo (fun s : ℝ≥0 ↦ (s : ℝ)) (Iio t) (Iio (t : ℝ)) from fun _ h ↦ h))⟩

/-- Proposition 5.1(a) for the explicit solution of the Poisson equation.
We choose a single predictable version B. Outside one null set, the formula
for B and its increments holds simultaneously at all nonnegative times. -/
theorem martingale_compensatedPhi_bracket (i j : V) :
    let ℱ := (positionFiltration P X
      (measurable_position_history_finite hconn hw hm hc ρ χ hind hlaw))₊
    let M := fun (t : ℝ≥0) (ω : Ω) ↦ compensatedPhi g c w ℓ ρ (Y ω) i j t
    let F := fun ω ↦ bracketIntegrand g w ℓ ρ (Y ω) i j
    let A := fun (t : ℝ≥0) (ω : Ω) ↦ ∫ u in (0 : ℝ)..(t : ℝ), F ω u
    (∀ t, MemLp (M t) 2 P) ∧ (∀ᵐ ω ∂P, IsCadlag (fun t ↦ M t ω)) ∧
    Martingale M ℱ P ∧ Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) ℱ P ∧
    ∃ B : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ B ∧
      (∀ᵐ ω ∂P, (∀ t, B t ω = A t ω) ∧
        ∀ s t : ℝ≥0, B t ω - B s ω = ∫ u in (s : ℝ)..(t : ℝ), F ω u) ∧
      (∀ ω, B 0 ω = 0 ∧ Continuous (fun t ↦ B t ω) ∧ Monotone (fun t ↦ B t ω)) ∧
      Martingale (fun t ω ↦ M t ω ^ 2 - B t ω) ℱ P := by
  intro ℱ M F A
  have hX := measurable_position_history_finite hconn hw hm hc ρ χ hind hlaw
  have hcad : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ M t ω) := by
    filter_upwards [ae_isCadlag_compensatedPhi hconn hw hm hc hC ρ P χ hind hlaw] with ω hω
    exact cadlag_nonneg (f := compensatedPhi g c w ℓ ρ (Y ω) i j) (hω i j)
  have hgood := ae_bracket_paths hconn hw hm hc hC ρ χ hind hlaw i j
  have hb (sq : Bool) (T : ℝ≥0) :
      ∃ C ≥ 0, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → |Z ω i j sq t| ≤ C := by
    obtain ⟨C, hC', h⟩ := exists_bound_pairProcess hconn hw hc hC ρ χ hind hlaw i j sq T.2
    exact ⟨C, hC', h.mono fun ω hω t ht ↦ hω t ⟨t.2, ht⟩⟩
  have hM : Martingale M ℱ P := by
    refine martingale_rightCont_of_bounded (ℱ := positionFiltration P X hX)
      (martingale_pairProcess hconn hw hm hc hC ρ χ hind hlaw i j false hX) (hb false) ?_
    exact hcad.mono fun _ hω t ↦ continuousWithinAt_Ioi_iff_Ici.mp (hω.1 t)
  have hMA : Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) ℱ P := by
    refine martingale_rightCont_of_bounded (ℱ := positionFiltration P X hX)
      (martingale_pairProcess hconn hw hm hc hC ρ χ hind hlaw i j true hX) (hb true) ?_
    filter_upwards [hcad, hgood] with ω hr ha
    exact fun t ↦ ((continuousWithinAt_Ioi_iff_Ici.mp (hr.1 t)).pow 2).sub
      ha.2.1.continuousWithinAt
  obtain ⟨B, hp, he, hcB, hMB⟩ := exists_predictable_bracket (A := A) hM hMA hgood
  refine ⟨fun t ↦ memLp_compensatedPhi hconn hw hm hc hC ρ P χ hind hlaw i j t.2 2,
    hcad, hM, hMA, B, hp, ?_, hcB, hMB⟩
  filter_upwards [he, ae_clock_regular hconn P χ hind hlaw,
    ae_tendsto_skeleton_time_of_finite hconn hw hm hc ρ P χ hind hlaw] with ω hB hω hd
  refine ⟨hB, fun s t ↦ ?_⟩
  rw [hB t, hB s]
  exact intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_bracketIntegrand hconn hw hc hω.1 hC hd i j t.2)
    (intervalIntegrable_bracketIntegrand hconn hw hc hω.1 hC hd i j s.2)

end NonlinearVRJP
