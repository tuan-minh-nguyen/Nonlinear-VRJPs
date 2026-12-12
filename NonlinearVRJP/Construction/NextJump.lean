/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.OutgoingLaw
import NonlinearVRJP.Construction.ConditionalRace
import NonlinearVRJP.Construction.StrictWinner

/-!
# The next jump given the observed history

For Proposition 2.1 (`paper/main.tex`, lines 275–306), we compute the
conditional distribution of the holding time and the next vertex at
every jump number. The test event may depend jointly on the history
and the holding time, so we may also test survival to a specified time.
-/

public section

open SimpleGraph Set MeasureTheory ProbabilityTheory Filter

namespace NonlinearVRJP

variable {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Nontrivial V] [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [G.LocallyFinite] {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t)
  (hm : MonotoneOn w (Ici c))
  (hwm : Measurable (fun t ↦ w (max c t))) (hc : ∀ v, c ≤ ℓ v)
  (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "S" => (fun ω ↦ skeleton g w ℓ ρ (fun e k ↦ χ e k ω))
local notation "H" => (fun ω ↦ jumpHistory g w ℓ ρ (fun e k ↦ χ e k ω))

include hw hc hind hlaw

include hwm in
open Classical in
/-- Conditional on the history at step n and the current vertex v,
the holding time has exponential law with rate the sum of the weights
of the neighbours. The destination j has probability proportional to
its weight and is conditionally independent of the holding time. -/
theorem measure_next_jump_of_measurable (n : ℕ) (v : V) (j : G.neighborSet v)
    {B : Set ((Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ)) × ℝ)} (hB : MeasurableSet B) :
    P {ω | (S ω n).pos = v ∧ (S ω (n+1)).pos = j.val ∧
      (H ω n, (S ω (n+1)).time - (S ω n).time) ∈ B} =
    ∫⁻ ω, if (S ω n).pos = v then
      let r := fun i : G.neighborSet v ↦ w ((S ω n).localTime i)
      ENNReal.ofReal (r j / ∑ i, r i) * expMeasure (∑ i, r i) {u | (H ω n, u) ∈ B}
      else 0 ∂P := by
  let Hist := Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ)
  let h := fun ω ↦ H ω n
  let x := fun z : Hist ↦ (z (Fin.last n)).2.1
  let L := fun (z : Hist) (i : G.neighborSet v) ↦ (z (Fin.last n)).2.2.1 i
  let r := fun (z : Hist) (i : G.neighborSet v) ↦ w (max c (L z i))
  let R := fun ω (i : G.neighborSet v) ↦ (S ω n).residual ⟨(v,i), i.property⟩
  let D := {p : Hist × ℝ | x p.1 = v ∧ p ∈ B}
  have hχ : ∀ d k, AEMeasurable (χ d k) P := fun d k ↦ (hlaw d k).aemeasurable
  have hn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ h' ↦ h'.1
  have hH : AEMeasurable h P := aemeasurable_jumpHistory_of_measurable g ρ hw hwm hc hχ hn n
  have hR : AEMeasurable R P := AEMeasurable.of_eval fun i ↦
    (aemeasurable_skeleton_of_measurable g ρ hw hwm hc hχ hn n).2.2.2.1 _
  have hX : Measurable x := (measurable_pi_apply (Fin.last n)).snd.fst
  have hD : MeasurableSet D :=
    ((hX.comp measurable_fst) (measurableSet_singleton v)).inter hB
  have hr (i : G.neighborSet v) : Measurable (fun z ↦ r z i) :=
    hwm.comp ((measurable_pi_apply i.val).comp
      (measurable_pi_apply (Fin.last n)).snd.snd.fst)
  have hrate : ∀ᵐ ω ∂P, r (h ω) = fun i : G.neighborSet v ↦ w ((S ω n).localTime i) := by
    filter_upwards [hn] with ω hω
    funext i
    change w (max c ((S ω n).localTime i)) = _
    rw [max_eq_right ((hc i).trans ((admissible_skeleton (hG := g) (ρ := ρ) hw hc hω n).2 i))]
  have hstep := measure_conditional_race hH hR
    (map_history_outgoing_of_measurable hconn hw hwm hc ρ χ hind hlaw n v) r hr
    (fun _ _ ↦ hw _ (le_max_left _ _)) j hD
  have hd (ω : Ω) (u : ℝ) : (h ω, u) ∈ D ↔ (S ω n).pos = v ∧ (h ω, u) ∈ B := Iff.rfl
  refine (measure_congr ?_).trans (hstep.trans (lintegral_congr_ae ?_))
  · filter_upwards [hn, hrate, ae_residual_pos_of_measurable hconn hw hwm hc ρ P χ hind hlaw]
      with ω hω he hs
    simp only [hd, he, and_assoc]
    exact and_congr_right fun hv ↦ skeleton_step_iff_strict_min hw hc hω hs n v j hv
      {u | (H ω n, u) ∈ B}
  · filter_upwards [hrate] with ω he
    by_cases hv : (S ω n).pos = v <;> simp [hd, hv, he]
    rfl

include hm in
open Classical in
/-- Conditional jump law for nondecreasing reinforcement. -/
theorem measure_next_jump (n : ℕ) (v : V) (j : G.neighborSet v)
    {B : Set ((Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ)) × ℝ)} (hB : MeasurableSet B) :
    P {ω | (S ω n).pos = v ∧ (S ω (n+1)).pos = j.val ∧
      (H ω n, (S ω (n+1)).time - (S ω n).time) ∈ B} =
    ∫⁻ ω, if (S ω n).pos = v then
      let r := fun i : G.neighborSet v ↦ w ((S ω n).localTime i)
      ENNReal.ofReal (r j / ∑ i, r i) * expMeasure (∑ i, r i) {u | (H ω n, u) ∈ B}
      else 0 ∂P :=
  measure_next_jump_of_measurable
    hconn hw (measurable_weight_max_of_monotoneOn hm) hc ρ χ hind hlaw n v j hB

end NonlinearVRJP
