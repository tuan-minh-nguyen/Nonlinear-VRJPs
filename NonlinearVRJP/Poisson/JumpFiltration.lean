/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.JumpConditional
public import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The local times in the filtration of the position

The past in `paper/main.tex`, line 101, consists of observations of the
position. For the conditional bounds in lines 1254–1266 and 1575–1586, we
recover the occupation times up to t from observations at rational times
strictly before t. We work with any filtration observing the position.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph

namespace NonlinearVRJP

/-- We recover an occupation integral from rational observations. A path
constant on a right neighbourhood of each time u visits v at u precisely
when it visits v at all rational times in some open interval (u,q). -/
private lemma exists_measurable_occupation {V Ω : Type*} [DecidableEq V] [MeasurableSpace Ω]
    {X : ℝ → Ω → V} {v : V} {t : ℝ} (ht : 0 ≤ t)
    (hX : ∀ u ∈ Ioo 0 t, MeasurableSet {ω | X u ω = v}) :
    ∃ J : Ω → ℝ, StronglyMeasurable J ∧ ∀ ω,
      (∀ u ∈ Ioo 0 t, ∃ a > u, ∀ r ∈ Ioo u a, X r ω = X u ω) →
      J ω = ∫ u in (0 : ℝ)..t, if X u ω = v then (1 : ℝ) else 0 := by
  let D := ⋃ q : ℚ, ⋃ (_ : (q : ℝ) < t),
    (Iio (q : ℝ) ×ˢ (univ : Set Ω)) ∩
      ⋂ r : ℚ, ⋂ (_ : (r : ℝ) ∈ Ioo 0 (q : ℝ)),
        (Ici (r : ℝ) ×ˢ univ) ∪ (univ ×ˢ {ω | X r ω = v})
  have hD : MeasurableSet D := by
    refine MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun hq ↦ ?_
    refine (measurableSet_Iio.prod MeasurableSet.univ).inter
      (MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun hr ↦ ?_)
    exact (measurableSet_Ici.prod MeasurableSet.univ).union (MeasurableSet.univ.prod
      (hX _ ⟨hr.1, hr.2.trans hq⟩))
  let F := D.indicator (fun _ ↦ (1 : ℝ))
  have hF : StronglyMeasurable F := stronglyMeasurable_const.indicator hD
  refine ⟨fun ω ↦ ∫ u in (0 : ℝ)..t, F (u,ω), ?_, ?_⟩
  · simp_rw [intervalIntegral.integral_of_le ht]
    exact hF.integral_prod_left'
  intro ω hω
  refine intervalIntegral.integral_congr_Ioo_of_le ht ?_
  intro u hu
  obtain ⟨a, ha, hloc⟩ := hω u hu
  have he : (u,ω) ∈ D ↔ X u ω = v := by
    constructor
    · intro h
      obtain ⟨q, -, hq, hq'⟩ := mem_iUnion₂.mp h
      obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (lt_min ha (show u < (q : ℝ) from hq.1))
      have hmem := mem_iInter₂.mp hq' r ⟨hu.1.trans hr, (lt_min_iff.mp hr').2⟩
      have hrv := hmem.resolve_left (fun h' ↦ hr.not_ge h'.1)
      exact (hloc _ ⟨hr, (lt_min_iff.mp hr').1⟩).symm.trans hrv.2
    · intro h
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_min ha hu.2)
      refine mem_iUnion₂.mpr ⟨q, (lt_min_iff.mp hq').2, ⟨hq, mem_univ _⟩,
        mem_iInter₂.mpr fun r hr ↦ ?_⟩
      rcases le_or_gt (r : ℝ) u with hr' | hr'
      · exact Or.inl ⟨hr', mem_univ _⟩
      exact Or.inr ⟨mem_univ _, (hloc _ ⟨hr', hr.2.trans (lt_min_iff.mp hq').1⟩).trans h⟩
  change F (u,ω) = _
  by_cases h : X u ω = v
  · exact (indicator_of_mem (he.mpr h) _).trans (ite_eq_left h).symm
  exact (indicator_of_notMem (mt he.mp h) _).trans (ite_eq_right h).symm

variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
  {G : SimpleGraph V} [G.LocallyFinite] [DecidableRel G.Adj]
  {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c))
  (hc : ∀ v, c ≤ ℓ v) (hC : ContDiffOn ℝ 1 w (Ici c))
  (ρ : V) [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (χ : G.Dart → ℕ → Ω → ℝ) (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)
  {ℱ : Filtration ℝ mΩ} {i j : V} {t : ℝ} {T : Ω → WithTop ℝ}

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "Y" => (fun ω e k ↦ χ e k ω)
local notation "M" => (fun ω ↦ compensatedPhi g c w ℓ ρ (Y ω))
local notation "L" => (fun ω ↦ localTime g w ℓ ρ (Y ω))
local notation "X" => (fun (u : ℝ) (ω : Ω) ↦ position g w ℓ ρ (Y ω) u)

include hw hm hc hind hlaw

omit [DecidableRel G.Adj] in
/-- In any filtration observing X, each local time at t has a version
measurable at t. We do not require completeness of the filtration. -/
theorem aestronglyMeasurable_localTime_of_position
    (hX : ∀ u : ℝ, 0 ≤ u → ∀ v : V, MeasurableSet[ℱ u] {ω : Ω | X u ω = v})
    (v : V) (ht : 0 ≤ t) :
    AEStronglyMeasurable[ℱ t] (fun ω ↦ L ω v t) P := by
  obtain ⟨J, hJ, he⟩ := @exists_measurable_occupation V Ω _ (ℱ t) X v t ht
    (fun u hu ↦ ℱ.mono hu.2.le _ (hX u hu.1.le v))
  refine ((stronglyMeasurable_const (b := ℓ v)).add hJ).aestronglyMeasurable.congr ?_
  filter_upwards [ae_clock_regular hconn P χ hind hlaw,
    ae_tendsto_skeleton_time_of_finite hconn hw hm hc ρ P χ hind hlaw] with ω hω htω
  have hloc (u) (hu : u ∈ Ioo 0 t) : ∃ a > u, ∀ r ∈ Ioo u a, X r ω = X u ω := by
    obtain ⟨n, hl, hr⟩ := exists_holding_interval_right rfl htω hu.1.le
    refine ⟨_, hr, fun r h ↦ ?_⟩
    exact (position_between_jumps hw hc hω.1 (hl.trans h.1.le) h.2).trans
      (position_between_jumps hw hc hω.1 hl hr).symm
  change ℓ v + J ω = _
  have h := integral_occupation hw hc hω.1 htω v ht (continuousOn_const (c := (1 : ℝ)))
  rw [he ω hloc, h, intervalIntegral.integral_const, smul_eq_mul, mul_one, add_sub_cancel]

omit [DecidableRel G.Adj] in
/-- In the complete filtration of Proposition 4.1 the actual local
times are measurable at the observation time. -/
theorem measurable_localTime_of_position [ℱ.IsComplete P]
    (hX : ∀ u : ℝ, 0 ≤ u → ∀ v : V, MeasurableSet[ℱ u] {ω : Ω | X u ω = v})
    (v : V) (ht : 0 ≤ t) : Measurable[ℱ t] (fun ω ↦ L ω v t) := by
  have h := aestronglyMeasurable_localTime_of_position hconn hw hm hc ρ χ hind hlaw hX v ht
  intro A hA
  refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P)
    (h.stronglyMeasurable_mk.measurable hA) ?_
  filter_upwards [h.ae_eq_mk] with ω hω
  exact iff_of_eq (congrArg (fun x ↦ x ∈ A) hω)

include hC

/-- At every stopping time T ≥ t we have the conditional second moment
bound of Proposition 5.5 for adjacent vertices and that of Proposition 5.7
for vertices at distance two. -/
theorem condExp_sq_jumpAt_stoppingTime
    (hX : ∀ u : ℝ, 0 ≤ u → ∀ v : V, MeasurableSet[ℱ u] {ω : Ω | X u ω = v})
    (i j : V) (ht : 0 ≤ t) (hT : IsStoppingTime ℱ T)
    (hle : ∀ᵐ ω ∂P, (t : WithTop ℝ) ≤ T ω) :
    let A := {ω | T ω < ⊤}
    let Z := P[A.indicator (fun x ↦ jumpAt (M x i j) ((T x).untopD 0) ^ 2) | ℱ t]
    let p := P[A.indicator (fun _ ↦ (1 : ℝ)) | ℱ t]
    (G.Adj i j → ∀ᵐ ω ∂P, Z ω ≤ (1 / (w (L ω i t) * w (L ω j t))) ^ 2 * p ω) ∧
    (G.dist i j = 2 → ∀ᵐ ω ∂P, Z ω ≤
      (2 / (w c * min (w (L ω i t)) (w (L ω j t)))) ^ 2 * p ω) := by
  have h (v : V) := aestronglyMeasurable_localTime_of_position hconn hw hm hc ρ χ hind hlaw hX v ht
  exact ⟨fun hij ↦ condExp_sq_jumpAt_le_of_adj hconn hw hm hc hC ρ χ hind hlaw hij ht
      (hT.measurable.mono hT.measurableSpace_le le_rfl).aemeasurable hle (ℱ.le t) (h i) (h j),
    fun hij ↦ condExp_sq_jumpAt_le_of_dist_eq_two hconn hw hm hc hC ρ χ hind hlaw hij ht
      (hT.measurable.mono hT.measurableSpace_le le_rfl).aemeasurable hle (ℱ.le t) (h i) (h j)⟩

end NonlinearVRJP
