/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.LiveObservation
import NonlinearVRJP.Construction.BeforeExplosion
import NonlinearVRJP.Construction.ObservedWeight

/-!
# Observed jump rates before explosion

For Proposition 2.1 (`paper/main.tex`, lines 99–113 and 295–311), on the event
that the process is at v at time t, we recover the local time of a neighbour
from rational observations up to t. We bound the rate using the weights in
the ball of radius two about v.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped NonlinearVRJP.Live

namespace NonlinearVRJP

variable {Ω V : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] [Nontrivial V] {G : SimpleGraph V} [G.LocallyFinite]
  {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t)
  (hm : Measurable (fun t ↦ w (max c t))) (hc : ∀ v, c ≤ ℓ v)
  (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "Y" => (fun ω e k ↦ χ e k ω)
local notation "S" => (fun ω ↦ skeleton g w ℓ ρ (Y ω))
local notation "L" => (fun ω ↦ localTime g w ℓ ρ (Y ω))
local notation "X" => (fun ω ↦ livePosition g w ℓ ρ (Y ω))

include hw hm hc hind hlaw

/-- When the process is alive at v, the jump rate towards its neighbour j is
observed at time t. We set the rate to zero on all other paths. -/
theorem observed_live_weight {t r : ℝ} (ht : 0 ≤ t)
    (hX : Measurable (fun ω (s : Icc (0 : ℝ) t) ↦ X ω s.val))
    (v : V) (j : G.neighborSet v) (hr : 0 ≤ r)
    (hbound : ∀ u, G.dist v u ≤ 2 → ∀ s ∈ Icc (ℓ u) (ℓ u + (t+1)), w s ≤ r) :
    let m := MeasurableSpace.comap (fun ω (s : Icc (0 : ℝ) t) ↦ X ω s.val) inferInstance
    let W := {ω | X ω t = some v}.indicator (fun ω ↦ w (L ω j t))
    AEStronglyMeasurable[m] W P ∧ Integrable W P ∧ (0 ≤ᵐ[P] W) := by
  classical
  intro m W
  let : MeasurableSpace Ω := mΩ
  have hpos (s : Icc (0 : ℝ) t) (u : V) : MeasurableSet[m] {ω | X ω s.val = some u} :=
    ⟨_, (show Measurable (fun z : Icc (0 : ℝ) t → Option V ↦ z s) from measurable_pi_apply s)
      (measurableSet_singleton (some u)), rfl⟩
  obtain ⟨J, hJ, he⟩ := @exists_measurable_occupation (Option V) Ω _ m
    (fun u ω ↦ X ω u) (some j.val) t ht (fun u hu ↦ hpos ⟨u, hu.1.le, hu.2.le⟩ j)
  have hn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ h ↦ h.1
  have hW : AEStronglyMeasurable[m] W P := by
    have hJ' : StronglyMeasurable[m] (fun ω ↦ ℓ j + J ω) :=
      (stronglyMeasurable_const (b := ℓ j)).add hJ
    have hm' := (hm.comp hJ'.measurable).stronglyMeasurable
    refine (hm'.indicator (hpos ⟨t, ht, le_rfl⟩ v)).aestronglyMeasurable.congr ?_
    filter_upwards [hn] with ω hω
    by_cases hv : X ω t = some v
    · obtain ⟨N, hN⟩ := (livePosition_eq_some_iff.mp hv).1
      have hloc (u) (hu : u ∈ Ioo 0 t) : ∃ a > u, ∀ s ∈ Ioo u a, X ω s = X ω u := by
        have hu' := hu.2.trans hN
        obtain ⟨n, hl, hu''⟩ := exists_holding_interval_of_alive hu.1.le ⟨N, hu'⟩
        refine ⟨_, hu'', fun s hs ↦ ?_⟩
        dsimp only at hs hl hu'' ⊢
        rw [livePosition_eq_some_of_lt hs.2, livePosition_eq_some_of_lt hu'',
          position_between_jumps hw hc hω (hl.trans hs.1.le) hs.2,
          position_between_jumps hw hc hω hl hu'']
      have heq : ℓ j + J ω = L ω j t := by
        dsimp only at hN ⊢
        rw [he ω hloc, localTime_eq_integral_before_explosion hw hc hω j ht ⟨N, hN⟩]
        refine congrArg (ℓ j + ·) (intervalIntegral.integral_congr_Ioo_of_le ht ?_)
        intro u hu
        dsimp only
        simp [livePosition_eq_some_of_lt (hu.2.trans hN)]
      have hle := (hc j).trans
        (localTime_mem_Icc (hG := g) (ρ := ρ) hw hc hω j ht).1
      simp only [W, indicator, mem_ofPred_eq, hv, ite_true, Function.comp_apply, heq, max_eq_right hle]
    · simp [W, indicator, hv]
  have hnn : 0 ≤ᵐ[P] W := by
    filter_upwards [hn] with ω hω
    exact indicator_apply_nonneg fun _ ↦ (hw _ ((hc j).trans
      (localTime_mem_Icc (hG := g) (ρ := ρ) hw hc hω j ht).1)).le
  refine ⟨hW, Integrable.of_bound (hW.mono (measurable_iff_comap_le.mp hX)) r ?_, hnn⟩
  filter_upwards [hn, hnn] with ω hω hω'
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ W ω from hω')]
  by_cases hv : ω ∈ {ω | X ω t = some v}
  · have hl := localTime_mem_Icc (hG := g) (ρ := ρ) hw hc hω j ht
    have hd : G.dist v j ≤ 2 := by rw [dist_eq_one_iff_adj.mpr j.property]; decide
    exact (indicator_of_mem hv _).le.trans (hbound j hd _
      ⟨hl.1, hl.2.trans (by gcongr; exact le_add_of_nonneg_right zero_le_one)⟩)
  exact (indicator_of_notMem hv _).le.trans hr

end NonlinearVRJP
