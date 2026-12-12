/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.NextJump
import NonlinearVRJP.Construction.CompensationDensity

/-!
# Testing the next jump against a nonnegative function

For the martingale in Proposition 5.1(a) (`paper/main.tex`, lines 882–924),
we integrate the conditional jump law from Proposition 2.1, lines 275–306.
The test function depends jointly on the past and on the absolute time
of the next jump.
-/

public section

open SimpleGraph Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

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
/-- Measurability of each jump rate at a fixed jump number. -/
theorem aemeasurable_skeleton_weight_of_measurable (n : ℕ) (i : V) :
    AEMeasurable (fun ω ↦ w ((S ω n).localTime i)) P := by
  have hχ : ∀ e k, AEMeasurable (χ e k) P := fun e k ↦ (hlaw e k).aemeasurable
  have hn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ h' ↦ h'.1
  have hL := (aemeasurable_skeleton_of_measurable g ρ hw hwm hc hχ hn n).2.2.1 i
  refine (hwm.comp_aemeasurable hL).congr ?_
  filter_upwards [hn] with ω hω
  exact congrArg w (max_eq_right ((hc i).trans
    ((admissible_skeleton (hG := g) (ρ := ρ) hw hc hω n).2 i)))

include hm in
/-- Measurability of the rates for nondecreasing reinforcement. -/
theorem aemeasurable_skeleton_weight (n : ℕ) (i : V) :
    AEMeasurable (fun ω ↦ w ((S ω n).localTime i)) P :=
  aemeasurable_skeleton_weight_of_measurable
    hconn hw (measurable_weight_max_of_monotoneOn hm) hc ρ χ hind hlaw n i

variable (n : ℕ) (v : V) (j : G.neighborSet v)

local notation "Hist" => (Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ))
local notation "r" => (fun (ω : Ω) (i : G.neighborSet v) ↦ w (SkeletonState.localTime (S ω n) i))
local notation "R" => (fun (ω : Ω) ↦ ∑ i : G.neighborSet v, r ω i)

include hwm in
open Classical in
/-- Joint measurability of the conditional density with respect to time. -/
theorem aemeasurable_jump_density_of_measurable :
    AEMeasurable (fun p : Ω × ℝ ↦
      if (S p.1 n).pos = v ∧ (S p.1 n).time ≤ p.2 then
        ENNReal.ofReal (r p.1 j) * ENNReal.ofReal (Real.exp (-R p.1 * (p.2 - (S p.1 n).time)))
      else 0) (P.prod volume) := by
  have hχ : ∀ e k, AEMeasurable (χ e k) P := fun e k ↦ (hlaw e k).aemeasurable
  have hn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ h' ↦ h'.1
  have hS := aemeasurable_skeleton_of_measurable g ρ hw hwm hc hχ hn n
  have hr (i : G.neighborSet v) : AEMeasurable (fun ω ↦ r ω i) P :=
    aemeasurable_skeleton_weight_of_measurable hconn hw hwm hc ρ χ hind hlaw n i
  have hR : AEMeasurable R P := Finset.aemeasurable_fun_sum _ fun i _ ↦ hr i
  have hD : NullMeasurableSet {p : Ω × ℝ | (S p.1 n).pos = v ∧ (S p.1 n).time ≤ p.2}
      (P.prod volume) :=
    (nullMeasurableSet_eq_fun hS.2.1.comp_fst aemeasurable_const).inter
      (nullMeasurableSet_le hS.1.comp_fst measurable_snd.aemeasurable)
  have h := ((hr j).comp_fst (ν := (volume : Measure ℝ))).ennreal_ofReal.mul
    (hR.comp_fst.neg.mul (measurable_snd.aemeasurable.sub hS.1.comp_fst)).exp.ennreal_ofReal
  refine (h.indicator₀ hD).congr (Eventually.of_forall fun p ↦ ?_)
  simp only [indicator, mem_ofPred_eq, Pi.mul_apply, Pi.neg_apply, Pi.sub_apply]

include hm in
open Classical in
/-- Measurability of the jump density for nondecreasing reinforcement. -/
theorem aemeasurable_jump_density :
    AEMeasurable (fun p : Ω × ℝ ↦
      if (S p.1 n).pos = v ∧ (S p.1 n).time ≤ p.2 then
        ENNReal.ofReal (r p.1 j) * ENNReal.ofReal (Real.exp (-R p.1 * (p.2 - (S p.1 n).time)))
      else 0) (P.prod volume) :=
  aemeasurable_jump_density_of_measurable
    hconn hw (measurable_weight_max_of_monotoneOn hm) hc ρ χ hind hlaw n v j

include hwm in
open Classical in
/-- The absolute jump time and destination tested against a function of
the history and time. -/
theorem lintegral_next_jump_density_of_measurable {f : Hist × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, if (S ω n).pos = v ∧ (S ω (n+1)).pos = j.val then
      f (H ω n, (S ω (n+1)).time) else 0 ∂P) =
      ∫⁻ ω, ∫⁻ u : ℝ, f (H ω n, u) *
        (if (S ω n).pos = v ∧ (S ω n).time ≤ u then ENNReal.ofReal (r ω j) *
          ENNReal.ofReal (Real.exp (-R ω * (u - (S ω n).time))) else 0) ∂volume ∂P := by
  have hχ : ∀ e k, AEMeasurable (χ e k) P := fun e k ↦ (hlaw e k).aemeasurable
  have hn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ h' ↦ h'.1
  have hS := aemeasurable_skeleton_of_measurable g ρ hw hwm hc hχ hn
  have hH := aemeasurable_jumpHistory_of_measurable g ρ hw hwm hc hχ hn n
  have hD : NullMeasurableSet {ω | (S ω n).pos = v ∧ (S ω (n+1)).pos = j.val} P :=
    (nullMeasurableSet_eq_fun (hS n).2.1 aemeasurable_const).inter
      (nullMeasurableSet_eq_fun (hS (n+1)).2.1 aemeasurable_const)
  have hL := aemeasurable_jump_density_of_measurable hconn hw hwm hc ρ χ hind hlaw n v j
  have hG : AEMeasurable (fun p : Ω × ℝ ↦ (H p.1 n, p.2)) (P.prod volume) :=
    hH.comp_fst.prodMk measurable_snd.aemeasurable
  refine (lintegral_congr ?_).trans
    (lintegral_density_of_tests hD (hH.prodMk (hS (n+1)).1) hG hL ?_ hf)
  · intro ω
    simp only [mem_ofPred_eq]
  intro A hA
  let T := fun z : Hist ↦ (z (Fin.last n)).1
  have hT : Measurable T := (measurable_pi_apply (Fin.last n)).fst
  let B := {p : Hist × ℝ | (p.1, T p.1 + p.2) ∈ A}
  have hB : MeasurableSet B :=
    (measurable_fst.prodMk ((hT.comp measurable_fst).add measurable_snd)) hA
  have he (ω : Ω) (s : ℝ) : (H ω n, s) ∈ B ↔ (H ω n, (S ω n).time + s) ∈ A := Iff.rfl
  refine (congrArg P ?_).trans ((measure_next_jump_of_measurable hconn hw hwm hc ρ χ hind hlaw n v j hB).trans
    (lintegral_congr_ae ?_))
  · ext ω
    simp only [mem_ofPred_eq, he, add_sub_cancel, and_assoc]
  filter_upwards [hn] with ω hω
  by_cases hv : (S ω n).pos = v
  · have hr (i : G.neighborSet v) : 0 < r ω i :=
      hw _ ((hc i).trans ((admissible_skeleton (hG := g) (ρ := ρ) hw hc hω n).2 i))
    have : Nonempty (G.neighborSet v) := ⟨j⟩
    have hR : 0 < R ω := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
    have ht := jump_density_of_expMeasure (hr j) hR (S ω n).time
      (A := {u | (H ω n, u) ∈ A}) (measurable_prodMk_left hA)
    simp only [ite_eq_left hv, he]
    refine ht.trans (lintegral_congr fun u ↦ ?_)
    by_cases hu : (H ω n, u) ∈ A <;> simp [hu, hv]
  · simp [hv]

include hm in
open Classical in
/-- Integration against the jump density for nondecreasing reinforcement. -/
theorem lintegral_next_jump_density {f : Hist × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, if (S ω n).pos = v ∧ (S ω (n+1)).pos = j.val then
      f (H ω n, (S ω (n+1)).time) else 0 ∂P) =
      ∫⁻ ω, ∫⁻ u : ℝ, f (H ω n, u) *
        (if (S ω n).pos = v ∧ (S ω n).time ≤ u then ENNReal.ofReal (r ω j) *
          ENNReal.ofReal (Real.exp (-R ω * (u - (S ω n).time))) else 0) ∂volume ∂P :=
  lintegral_next_jump_density_of_measurable
    hconn hw (measurable_weight_max_of_monotoneOn hm) hc ρ χ hind hlaw n v j hf

end NonlinearVRJP
