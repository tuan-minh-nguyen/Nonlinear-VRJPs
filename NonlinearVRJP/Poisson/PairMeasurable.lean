/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.PairEvent
public import NonlinearVRJP.Poisson.JumpStopping

/-!
# The two occupation ratios in the terminal σ-algebra

For Propositions 5.5 and 5.7 (`paper/main.tex`, lines 1068–1070 and
1374–1382), we prove measurability of the events of positive limit
inferior with respect to the observations of the position.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter SimpleGraph
open scoped NNReal MeasureTheory.Filtration

namespace NonlinearVRJP

private theorem measurableSet_pos_liminf_of_complete {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsComplete P] (f : Ω → ℝ → ℝ)
    (hf : ∀ t : ℝ≥0, Measurable[𝓕 t] (fun ω ↦ f ω t))
    (hc : ∀ᵐ ω ∂P, ContinuousOn (f ω) (Ioi 0)) :
    MeasurableSet[⨆ t, 𝓕 t] {ω | 0 < liminf (f ω) atTop} := by
  have hle (t : ℝ≥0) : 𝓕 t ≤ ⨆ s, 𝓕 s := le_iSup (fun s ↦ 𝓕 s) t
  exact measurableSet_pos_liminf (mΩ := mΩ) (P := P) (m := ⨆ s, 𝓕 s) (f := f)
    (fun A hA ↦ hle 0 A (Filtration.IsComplete.measurableSet_of_null hA 0))
    (fun t ht ↦ (hf ⟨t, ht⟩).mono (hle ⟨t, ht⟩) le_rfl) hc

variable {Ω V : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
  [Nontrivial V] [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [G.LocallyFinite]
  {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t)
  (hm : MonotoneOn w (Ici c)) (hc : ∀ v, c ≤ ℓ v) (hC : ContDiffOn ℝ 1 w (Ici c))
  (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "Y" => (fun ω e k ↦ χ e k ω)
local notation "X" => (fun ω ↦ position g w ℓ ρ (Y ω))
local notation "L" => (fun ω ↦ localTime g w ℓ ρ (Y ω))
local notation "ℱ" => (positionFiltration P X
  (measurable_position_history_finite hconn hw hm hc ρ χ hind hlaw))₊

include hw hm hc hC hind hlaw

/-- The first ratio compares the smaller of the two weights with the
total weight. The second compares the smaller of the two local times
with the elapsed time. -/
theorem measurableSet_pair_ratios (i j : V) :
    MeasurableSet[⨆ t, ℱ t] {ω | 0 < liminf
      (fun t ↦ min (w (L ω i t)) (w (L ω j t)) / (∑ k, w (L ω k t))) atTop} ∧
    MeasurableSet[⨆ t, ℱ t] {ω | 0 < liminf
      (fun t ↦ min (L ω i t) (L ω j t) / t) atTop} := by
  constructor
  · refine measurableSet_pos_liminf_of_complete (P := P) ℱ
      (fun ω t ↦ min (w (L ω i t)) (w (L ω j t)) / (∑ k, w (L ω k t))) ?_ ?_
    · intro t
      have h (v : V) : Measurable[ℱ t] (fun ω ↦ w (L ω v t)) :=
        measurable_weight_right hconn hw hm hc hC ρ χ hind hlaw v t
      exact ((h i).min (h j)).div (Finset.measurable_fun_sum _ fun v _ ↦ h v)
    filter_upwards [ae_clock_regular hconn P χ hind hlaw] with ω hω
    have hlo (v : V) (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : c ≤ L ω v t :=
      (hc v).trans (localTime_mem_Icc hw hc hω.1 v ht.le).1
    have hR (v : V) : ContinuousOn (fun t ↦ w (L ω v t)) (Ioi 0) :=
      hC.continuousOn.comp (lipschitzWith_localTime hw hc hω.1 v).continuous.continuousOn (hlo v)
    refine ((hR i).inf (hR j)).div (continuousOn_finsetSum _ fun k _ ↦ hR k) ?_
    exact fun t ht ↦ (Finset.sum_pos (fun v _ ↦ hw _ (hlo v t ht)) Finset.univ_nonempty).ne'
  · refine measurableSet_pos_liminf_of_complete (P := P) ℱ
      (fun ω t ↦ min (L ω i t) (L ω j t) / t) ?_ ?_
    · intro t
      have h (v : V) : Measurable[ℱ t] (fun ω ↦ L ω v t) :=
        measurable_localTime_right hconn hw hm hc ρ χ hind hlaw v t
      exact ((h i).min (h j)).div_const t
    filter_upwards [ae_clock_regular hconn P χ hind hlaw] with ω hω
    have hL (v : V) : Continuous (L ω v) := (lipschitzWith_localTime hw hc hω.1 v).continuous
    exact ((hL i).min (hL j)).continuousOn.div continuousOn_id (fun _ ht ↦ ht.ne')

end NonlinearVRJP
