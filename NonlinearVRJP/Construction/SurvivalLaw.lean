/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.NextJump
import NonlinearVRJP.Construction.RaceShift
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Survival to a deterministic observation time

For Proposition 2.1 (`paper/main.tex`, lines 295–306), we integrate over
the outgoing residuals at jump n. We allow an arbitrary measurable
nonnegative function of the history up to that jump.
-/

public section

open SimpleGraph Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace NonlinearVRJP

open Classical in
private theorem lintegral_conditional_survival {Ω α ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype ι] {P : Measure Ω} {H : Ω → α} {R : Ω → ι → ℝ}
    (hH : AEMeasurable H P) (hR : AEMeasurable R P)
    (hind : P.map (fun ω ↦ (H ω, R ω)) =
      (P.map H).prod (Measure.pi (fun _ : ι ↦ expMeasure 1)))
    {D : Set α} (hD : MeasurableSet D) {b : α → ι → ℝ}
    (hb : ∀ i, Measurable (fun z ↦ b z i)) (hp : ∀ z ∈ D, ∀ i, 0 ≤ b z i)
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, if H ω ∈ D ∧ ∀ i, b (H ω) i < R ω i then f (H ω) else 0 ∂P) =
      ∫⁻ ω, if H ω ∈ D then f (H ω) * ENNReal.ofReal (Real.exp (-(∑ i, b (H ω) i)))
        else 0 ∂P := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let Q := Measure.pi (fun _ : ι ↦ expMeasure 1)
  let F := fun p : α × (ι → ℝ) ↦ if p.1 ∈ D ∧ ∀ i, b p.1 i < p.2 i then f p.1 else 0
  have hF : Measurable F := by
    refine Measurable.ite ?_ (hf.comp measurable_fst) measurable_const
    simp only [ofPred_and, ofPred_forall]
    exact (measurable_fst hD).inter (MeasurableSet.iInter fun i ↦
      measurableSet_lt ((hb i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd))
  refine (lintegral_map' hF.aemeasurable (hH.prodMk hR)).symm.trans ?_
  rw [hind, lintegral_prod F hF.aemeasurable,
    lintegral_map' (hF.lintegral_prod_right' (ν := Q)).aemeasurable hH]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hd : H ω ∈ D
  · let A := {y : ι → ℝ | ∀ i, b (H ω) i < y i}
    have hA : MeasurableSet A := by
      simp only [A, ofPred_forall]
      exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)
    have hq : Q A = ENNReal.ofReal (Real.exp (-(∑ i, b (H ω) i))) := by
      simpa only [mem_univ, and_true, measure_univ, mul_one] using
        expMeasure_pi_shift (hp _ hd) MeasurableSet.univ
    have he : (fun y ↦ F (H ω, y)) = A.indicator (fun _ ↦ f (H ω)) := by
      funext y
      simp only [F, hd, true_and, indicator, A, mem_ofPred_eq]
    simp only [ite_eq_left hd]
    rw [he, lintegral_indicator_const hA, hq]
  · simp [F, hd]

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
/-- The conditional survival probability integrated against any measurable
nonnegative function of the history at jump n. -/
theorem lintegral_survival_of_measurable (n : ℕ) (v : V) (t : ℝ)
    {f : (Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ)) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, if (S ω n).pos = v ∧ (S ω n).time ≤ t ∧ t < (S ω (n+1)).time
      then f (H ω n) else 0 ∂P) =
    ∫⁻ ω, if (S ω n).pos = v ∧ (S ω n).time ≤ t then
      f (H ω n) * ENNReal.ofReal (Real.exp (-(∑ j : G.neighborSet v, w ((S ω n).localTime j)) *
        (t - (S ω n).time))) else 0 ∂P := by
  let Hist := Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ)
  let h := fun ω ↦ H ω n
  let T := fun z : Hist ↦ (z (Fin.last n)).1
  let D := {z : Hist | (z (Fin.last n)).2.1 = v ∧ T z ≤ t}
  let b := fun (z : Hist) (i : G.neighborSet v) ↦
    w (max c ((z (Fin.last n)).2.2.1 i)) * (t - T z)
  let R := fun ω (i : G.neighborSet v) ↦ (S ω n).residual ⟨(v,i), i.property⟩
  have hχ : ∀ e k, AEMeasurable (χ e k) P := fun e k ↦ (hlaw e k).aemeasurable
  have hn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ h' ↦ h'.1
  have hH : AEMeasurable h P := aemeasurable_jumpHistory_of_measurable g ρ hw hwm hc hχ hn n
  have hR : AEMeasurable R P := AEMeasurable.of_eval fun i ↦
    (aemeasurable_skeleton_of_measurable g ρ hw hwm hc hχ hn n).2.2.2.1 _
  have hT : Measurable T := (measurable_pi_apply (Fin.last n)).fst
  have hD : MeasurableSet D :=
    ((measurable_pi_apply (Fin.last n)).snd.fst (measurableSet_singleton v)).inter
      (measurableSet_le hT measurable_const)
  have hb (i : G.neighborSet v) : Measurable (fun z ↦ b z i) :=
    (hwm.comp ((measurable_pi_apply i.val).comp
      (measurable_pi_apply (Fin.last n)).snd.snd.fst)).mul (measurable_const.sub hT)
  have hp (z : Hist) (hz : z ∈ D) (i) : 0 ≤ b z i :=
    mul_nonneg (hw _ (le_max_left _ _)).le (sub_nonneg.mpr hz.2)
  have hd (ω : Ω) : h ω ∈ D ↔ (S ω n).pos = v ∧ (S ω n).time ≤ t := Iff.rfl
  have hb' : ∀ᵐ ω ∂P, b (h ω) = fun i : G.neighborSet v ↦
      w ((S ω n).localTime i) * (t - (S ω n).time) := by
    filter_upwards [hn] with ω hω
    funext i
    change w (max c ((S ω n).localTime i)) * (t - (S ω n).time) = _
    rw [max_eq_right ((hc i).trans ((admissible_skeleton (hG := g) (ρ := ρ) hw hc hω n).2 i))]
  have hs := lintegral_conditional_survival hH hR
    (map_history_outgoing_of_measurable hconn hw hwm hc ρ χ hind hlaw n v) hD hb hp hf
  refine (lintegral_congr_ae ?_).trans (hs.trans (lintegral_congr_ae ?_))
  · filter_upwards [hn, hb'] with ω hω he
    simp only [hd, he, and_assoc]
    by_cases hv : (S ω n).pos = v
    · subst v
      have hr (i : V) : 0 < w ((S ω n).localTime i) :=
        hw _ ((hc i).trans ((admissible_skeleton (hG := g) (ρ := ρ) hw hc hω n).2 i))
      have hh : t < (S ω (n+1)).time ↔ ∀ i : G.neighborSet (S ω n).pos,
          w ((S ω n).localTime i) * (t - (S ω n).time) < R ω i := by
        rw [skeleton_succ_time, add_comm, ← sub_lt_iff_lt_add]
        constructor
        · intro h' i
          exact (lt_div_iff₀' (hr i)).mp (h'.trans_le ((S ω n).ratio_next_le g w i))
        · intro h'
          exact (lt_div_iff₀' (hr _)).mpr (h' ((S ω n).next g w))
      simp only [hh]
      rfl
    · simp only [hv, false_and, ite_false]
  · filter_upwards [hb'] with ω he
    simp only [hd, he, ← Finset.sum_mul, neg_mul]
    rfl

include hm in
open Classical in
/-- Conditional survival for nondecreasing reinforcement. -/
theorem lintegral_survival (n : ℕ) (v : V) (t : ℝ)
    {f : (Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ)) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, if (S ω n).pos = v ∧ (S ω n).time ≤ t ∧ t < (S ω (n+1)).time
      then f (H ω n) else 0 ∂P) =
    ∫⁻ ω, if (S ω n).pos = v ∧ (S ω n).time ≤ t then
      f (H ω n) * ENNReal.ofReal (Real.exp (-(∑ j : G.neighborSet v, w ((S ω n).localTime j)) *
        (t - (S ω n).time))) else 0 ∂P :=
  lintegral_survival_of_measurable
    hconn hw (measurable_weight_max_of_monotoneOn hm) hc ρ χ hind hlaw n v t hf

include hwm in
open Classical in
/-- Probability of being in the n-th holding interval at t with prescribed
history and current vertex. -/
theorem measure_survival_of_measurable (n : ℕ) (v : V) (t : ℝ)
    {A : Set (Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ))} (hA : MeasurableSet A) :
    P {ω | (S ω n).pos = v ∧ H ω n ∈ A ∧ (S ω n).time ≤ t ∧ t < (S ω (n+1)).time} =
    ∫⁻ ω, if (S ω n).pos = v ∧ H ω n ∈ A ∧ (S ω n).time ≤ t then
      ENNReal.ofReal (Real.exp (-(∑ j : G.neighborSet v, w ((S ω n).localTime j)) *
        (t - (S ω n).time))) else 0 ∂P := by
  let D := {ω | (S ω n).pos = v ∧ H ω n ∈ A ∧ (S ω n).time ≤ t ∧ t < (S ω (n+1)).time}
  have hχ : ∀ e k, AEMeasurable (χ e k) P := fun e k ↦ (hlaw e k).aemeasurable
  have hn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ h' ↦ h'.1
  have hH := aemeasurable_jumpHistory_of_measurable g ρ hw hwm hc hχ hn n
  have hS := aemeasurable_skeleton_of_measurable g ρ hw hwm hc hχ hn
  have hD : NullMeasurableSet D P := by
    simp only [D, ofPred_and]
    exact (nullMeasurableSet_eq_fun (hS n).2.1 aemeasurable_const).inter
      ((hH.nullMeasurableSet_preimage hA).inter
        ((nullMeasurableSet_le (hS n).1 aemeasurable_const).inter
          (nullMeasurableSet_lt aemeasurable_const (hS (n+1)).1)))
  have h := lintegral_survival_of_measurable hconn hw hwm hc ρ χ hind hlaw n v t
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hA)
  rw [← one_mul (P D), ← lintegral_indicator_const₀ hD]
  refine (lintegral_congr ?_).trans (h.trans (lintegral_congr ?_))
  · intro ω
    by_cases ha : H ω n ∈ A <;> simp [D, indicator, ha]
  · intro ω
    by_cases ha : H ω n ∈ A <;> simp [indicator, ha]

include hm in
open Classical in
/-- Survival with prescribed history for nondecreasing reinforcement. -/
theorem measure_survival (n : ℕ) (v : V) (t : ℝ)
    {A : Set (Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ))} (hA : MeasurableSet A) :
    P {ω | (S ω n).pos = v ∧ H ω n ∈ A ∧ (S ω n).time ≤ t ∧ t < (S ω (n+1)).time} =
    ∫⁻ ω, if (S ω n).pos = v ∧ H ω n ∈ A ∧ (S ω n).time ≤ t then
      ENNReal.ofReal (Real.exp (-(∑ j : G.neighborSet v, w ((S ω n).localTime j)) *
        (t - (S ω n).time))) else 0 ∂P :=
  measure_survival_of_measurable hconn hw (measurable_weight_max_of_monotoneOn hm) hc
    ρ χ hind hlaw n v t hA

end NonlinearVRJP
