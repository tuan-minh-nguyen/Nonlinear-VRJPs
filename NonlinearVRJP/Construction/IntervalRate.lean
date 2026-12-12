/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.ObservationPartition
import NonlinearVRJP.Construction.SurvivalLaw
import NonlinearVRJP.Construction.JumpInterval
import NonlinearVRJP.Construction.RateBounds
import NonlinearVRJP.Construction.SecondInterval

/-!
# First-order estimates on a holding interval

For Proposition 2.1 (`paper/main.tex`, lines 99–106), we compare the
probability that the next jump is to j before t+h with the integral of
its rate over the observed event. We include a lower bound with a factor
for survival after that jump.
-/

public section

open SimpleGraph Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace NonlinearVRJP

variable {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Nontrivial V] [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [G.LocallyFinite] {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t)
  (hm : MonotoneOn w (Ici c)) (hc : ∀ v, c ≤ ℓ v)
  (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "S" => (fun ω ↦ skeleton g w ℓ ρ (fun e k ↦ χ e k ω))
local notation "H" => (fun ω ↦ jumpHistory g w ℓ ρ (fun e k ↦ χ e k ω))
local notation "Y" => (fun ω e k ↦ χ e k ω)
local notation "L" => (fun ω ↦ localTime g w ℓ ρ (Y ω))
local notation "X" => (fun ω ↦ position g w ℓ ρ (Y ω))

include hw hm hc hind hlaw

open Classical in
/-- Integrate the rate at t against a past event on the nth holding interval. -/
private theorem lintegral_interval_weight (n : ℕ) (v : V) (j : G.neighborSet v)
    {A : Set (Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ))} (hA : MeasurableSet A)
    (t : ℝ) :
    (∫⁻ ω in {ω | (S ω n).pos = v ∧ H ω n ∈ A ∧ (S ω n).time ≤ t ∧
      t < (S ω (n+1)).time}, ENNReal.ofReal (w (L ω j t)) ∂P) =
    ∫⁻ ω, if (S ω n).pos = v ∧ H ω n ∈ A ∧ (S ω n).time ≤ t then
      ENNReal.ofReal (w ((S ω n).localTime j)) *
        ENNReal.ofReal (Real.exp (-(∑ i : G.neighborSet v, w ((S ω n).localTime i)) *
          (t - (S ω n).time))) else 0 ∂P := by
  let Hist := Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ)
  let f := fun z : Hist ↦ ENNReal.ofReal (w (max c ((z (Fin.last n)).2.2.1 j)))
  have hm' : Monotone (fun t ↦ w (max c t)) :=
    fun _ _ h ↦ hm (le_max_left _ _) (le_max_left _ _) (max_le_max_left c h)
  have hf : Measurable f :=
    (hm'.measurable.comp ((measurable_pi_apply j.val).comp
      (measurable_pi_apply (Fin.last n)).snd.snd.fst)).ennreal_ofReal
  have hn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ h ↦ h.1
  have hx : ∀ d k, AEMeasurable (χ d k) P := fun d k ↦ (hlaw d k).aemeasurable
  have hs := aemeasurable_skeleton g ρ hw hm hc hx hn
  have hd : NullMeasurableSet {ω | (S ω n).pos = v ∧ H ω n ∈ A ∧ (S ω n).time ≤ t ∧
      t < (S ω (n+1)).time} P :=
    ((hs n).2.1.nullMeasurableSet_preimage (measurableSet_singleton v)).inter
      (((aemeasurable_jumpHistory g ρ hw hm hc hx hn n).nullMeasurableSet_preimage hA).inter
        ((nullMeasurableSet_le (hs n).1 aemeasurable_const).inter
          (nullMeasurableSet_lt aemeasurable_const (hs (n+1)).1)))
  have he : ∀ᵐ ω ∂P, f (H ω n) = ENNReal.ofReal (w ((S ω n).localTime j)) := by
    filter_upwards [hn] with ω hω
    change ENNReal.ofReal (w (max c ((S ω n).localTime j))) = _
    rw [max_eq_right ((hc j).trans ((admissible_skeleton hw hc hω n).2 j))]
  rw [← lintegral_indicator₀ hd]
  refine Eq.trans ?_ ((lintegral_survival hconn hw hm hc ρ χ hind hlaw n v t
    (hf.indicator hA)).trans ?_)
  · refine lintegral_congr_ae ?_
    filter_upwards [hn, he] with ω hω heq
    simp only [Set.indicator, mem_ofPred_eq, heq]
    split_ifs with hp hq hi
    all_goals try first | rfl | tauto
    rw [localTime_neighbour_eq hw hc hω hp.2.2.1 hp.2.2.2.le hp.1 j]
  · refine lintegral_congr_ae ?_
    filter_upwards [he] with ω heq
    simp only [Set.indicator, heq]
    split_ifs <;> first | rfl | tauto | simp only [zero_mul]

/-- On the nth holding interval the comparison is uniform in the history
event and in the destination. -/
theorem measure_interval_rate {I t h : ℝ} {d : ℕ}
    (hℓ : ∀ u, ℓ u ≤ I) (hdeg : ∀ u, G.degree u ≤ d)
    (hh : 0 ≤ h) (n : ℕ) (v : V) (j : G.neighborSet v)
    {A : Set (Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ))} (hA : MeasurableSet A) :
    let M := (d : ℝ) * w (I + (t + 1))
    let W := ∫⁻ ω in {ω | (S ω n).pos = v ∧ H ω n ∈ A ∧ (S ω n).time ≤ t ∧
      t < (S ω (n+1)).time}, ENNReal.ofReal (w (L ω j t)) ∂P
    let B := {ω | (S ω n).pos = v ∧ H ω n ∈ A ∧ (S ω n).time ≤ t ∧ t < (S ω (n+1)).time ∧
      (S ω (n+1)).time ≤ t+h ∧ (S ω (n+1)).pos = j.val}
    ENNReal.ofReal (h * (1 - 2 * M * h)) * W ≤ ENNReal.ofReal (Real.exp (-M * h)) * P B ∧
      P B ≤ ENNReal.ofReal h * W := by
  classical
  intro M W B
  have hn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ q ↦ q.1
  have hrate : ∀ᵐ ω ∂P, (S ω n).time ≤ t →
      let r := fun i : G.neighborSet v ↦ w ((S ω n).localTime i)
      let R := ∑ i, r i
      0 < r j ∧ 0 < R ∧ R ≤ M := by
    filter_upwards [hn] with ω hω
    intro ht r R
    have hl (i : G.neighborSet v) : c ≤ (S ω n).localTime i :=
      (hc _).trans ((admissible_skeleton hw hc hω n).2 _)
    have hpos (i : G.neighborSet v) : 0 < r i := hw _ (hl i)
    have h0 : 0 ≤ (S ω n).time := monotone_skeleton_time hw hc hω (Nat.zero_le n)
    exact ⟨hpos j, Finset.sum_pos (fun i _ ↦ hpos i) ⟨j, Finset.mem_univ j⟩,
      sum_neighbour_weight_le hw hm hc hω hℓ hdeg (h0.trans ht)
        (ht.trans (le_add_of_nonneg_right zero_le_one)) v⟩
  unfold B W
  rw [lintegral_interval_weight hconn hw hm hc ρ χ hind hlaw n v j hA t,
    measure_jump_interval hconn hw hm hc ρ χ hind hlaw n v j hA t hh]
  constructor
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hrate] with ω hr
    split
    · rename_i hp
      obtain ⟨hrj, hR, hM⟩ := hr hp.2.2
      dsimp only
      rw [← mul_assoc (ENNReal.ofReal (h * _)), ← mul_assoc (ENNReal.ofReal (Real.exp _))]
      apply mul_le_mul_left
      rw [mul_comm (ENNReal.ofReal (h * _)), ← ENNReal.ofReal_mul hrj.le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc _ h (1 - _)]
      exact ENNReal.ofReal_le_ofReal (jump_rate_bounds hrj hR hM hh).1
    · simp
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hrate] with ω hr
    split
    · rename_i hp
      obtain ⟨hrj, hR, hM⟩ := hr hp.2.2
      dsimp only
      rw [← mul_assoc (ENNReal.ofReal h)]
      apply mul_le_mul_left
      rw [mul_comm (ENNReal.ofReal h), ← ENNReal.ofReal_mul hrj.le]
      exact ENNReal.ofReal_le_ofReal (jump_rate_bounds hrj hR hM hh).2
    · simp

end NonlinearVRJP
