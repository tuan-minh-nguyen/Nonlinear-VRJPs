/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.HistoryMeasurable
public import NonlinearVRJP.Construction.ResidualPos
import NonlinearVRJP.Construction.ResidualLaw
import NonlinearVRJP.Construction.ResidualShift
import NonlinearVRJP.Construction.ClockShift

/-!
# Conditional survival probabilities at arbitrary jump times

For Proposition 2.1 (`paper/main.tex`, lines 275–298), we condition on the
history up to jump n. We partition according to the number of traversals
of the selected directed edge. On each part we may translate its current
clock by a fixed amount. The event involving the history and any finite
number of other residual clocks is unchanged under this translation.
-/

public section

open SimpleGraph Set Filter MeasureTheory ProbabilityTheory

namespace NonlinearVRJP

variable {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private lemma measure_partition_nat {D : Set Ω} (hd : NullMeasurableSet D P)
    {f : Ω → ℕ} (hf : AEMeasurable f P) :
    P D = ∑' m : ℕ, P {ω | f ω = m ∧ ω ∈ D} := by
  let U := fun m : ℕ ↦ {ω | f ω = m ∧ ω ∈ D}
  have he : D = ⋃ m, U m := by ext ω; simp [U]
  have h (m : ℕ) : NullMeasurableSet (U m) P :=
    (nullMeasurableSet_eq_fun hf aemeasurable_const).inter hd
  refine (congrArg P he).trans (measure_iUnion₀ ?_ h)
  intro i j hij
  exact Disjoint.aedisjoint (Set.disjoint_left.mpr fun _ hi hj ↦ hij (hi.1.symm.trans hj.1))

variable [Nontrivial V] [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [G.LocallyFinite] {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t)
  (hm : MonotoneOn w (Ici c))
  (hwm : Measurable (fun t ↦ w (max c t))) (hc : ∀ v, c ≤ ℓ v)
  (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "Y" => (fun ω e k ↦ χ e k ω)
local notation "S" => (fun ω ↦ skeleton g w ℓ ρ (Y ω))
local notation "H" => (fun ω ↦ jumpHistory g w ℓ ρ (Y ω))
local notation "X" => (fun p : G.Dart × ℕ ↦ χ (Prod.fst p) (Prod.snd p))
local notation "Z" => (fun ω (q : G.Dart × ℕ) ↦ χ (Prod.fst q) (Prod.snd q) ω)
local notation "C" => (fun (x : G.Dart × ℕ → ℝ) e k ↦ x (e,k))

include hw hc hind hlaw

include hwm in
private lemma ae_strict_after_shift [DecidableEq (G.Dart × ℕ)]
    (i : G.Dart × ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∀ᵐ ω ∂P, a < X i ω → ∀ k d, 0 <
      (skeleton g w ℓ ρ (fun e j ↦ χ e j ω - if (e,j) = i then a else 0) k).residual d := by
  have : Countable G.Dart := Dart.toProd_injective.countable
  have hx : ∀ e k, AEMeasurable (χ e k) P := fun e k ↦ (hlaw e k).aemeasurable
  have hnn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ h ↦ h.1
  let B := {x : G.Dart × ℕ → ℝ | ¬ ∀ k d, 0 < (skeleton g w ℓ ρ (C x) k).residual d}
  have hB : NullMeasurableSet B (P.map Z) := by
    apply NullMeasurableSet.compl (s := {x | ∀ k d,
      0 < (skeleton g w ℓ ρ (C x) k).residual d})
    simp only [ofPred_forall]
    refine NullMeasurableSet.iInter fun k ↦ NullMeasurableSet.iInter fun d ↦
      nullMeasurableSet_lt aemeasurable_const ?_
    exact (aemeasurable_skeleton_of_measurable (χ := fun e j x ↦ C x e j) g ρ hw hwm hc
      (fun _ _ ↦ (measurable_pi_apply _).aemeasurable) (ae_regular_map_clocks hx hnn) k).2.2.2.1 d
  have h := measure_clock_shift₀ X hind (fun q ↦ hlaw q.1 q.2) i ha B hB
  have h0 : P {ω | Z ω ∈ B} = 0 := ae_iff.mp (ae_residual_pos_of_measurable hconn hw hwm hc ρ P χ hind hlaw)
  rw [show P {ω | (fun j ↦ X j ω) ∈ B} = 0 from h0, mul_zero] at h
  rw [ae_iff]
  simp only [not_forall, exists_prop]
  simpa only [B, Set.mem_ofPred_eq, not_forall] using h

include hwm in
private lemma residual_survival_insert [DecidableEq G.Dart] (n : ℕ)
    {A : Set (Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ))} (hA : MeasurableSet A)
    (e : G.Dart) {I : Finset G.Dart} (he : e ∉ I)
    (a : G.Dart → ℝ) (ha : 0 ≤ a e) :
    P {ω | H ω n ∈ A ∧ ∀ d ∈ insert e I, a d < (S ω n).residual d} =
      ENNReal.ofReal (Real.exp (-(a e))) *
        P {ω | H ω n ∈ A ∧ ∀ d ∈ I, a d < (S ω n).residual d} := by
  have : Countable G.Dart := Dart.toProd_injective.countable
  have hx : ∀ d k, AEMeasurable (χ d k) P := fun d k ↦ (hlaw d k).aemeasurable
  have hnn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ h ↦ h.1
  have hj := (aemeasurable_skeleton_of_measurable g ρ hw hwm hc hx hnn n).2.2.2.2 e
  have hD (J : Finset G.Dart) := nullMeasurableSet_history_of_measurable g ρ hw hwm hc hx hnn n hA J a
  rw [measure_partition_nat (hD (insert e I)) hj, measure_partition_nat (hD I) hj,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  let B := {x : G.Dart × ℕ → ℝ | (skeleton g w ℓ ρ (C x) n).jumps e = m ∧
    jumpHistory g w ℓ ρ (C x) n ∈ A ∧ ∀ d ∈ I, a d < (skeleton g w ℓ ρ (C x) n).residual d}
  have hB : NullMeasurableSet B (P.map Z) := by
    have hnn' := ae_regular_map_clocks hx hnn
    have hm' (d : G.Dart) (k : ℕ) : AEMeasurable (fun x ↦ C x d k) (P.map Z) :=
      (measurable_pi_apply (d,k)).aemeasurable
    have hj' := (aemeasurable_skeleton_of_measurable g ρ hw hwm hc hm' hnn' n).2.2.2.2 e
    exact (nullMeasurableSet_eq_fun hj' aemeasurable_const).inter
      (nullMeasurableSet_history_of_measurable g ρ hw hwm hc hm' hnn' n hA I a)
  refine (measure_congr ?_).trans
    (measure_clock_shift₀ X hind (fun q ↦ hlaw q.1 q.2) (e,m) ha B hB)
  filter_upwards [hnn, ae_residual_pos_of_measurable hconn hw hwm hc ρ P χ hind hlaw,
    ae_strict_after_shift hconn hw hwm hc ρ χ hind hlaw (e,m) ha] with ω hω hs hs'
  exact residual_shift_iff (ψ := fun d j ↦ χ d j ω - if (d,j) = (e,m) then a e else 0)
    hw hc hω hs e m n ha (by simp) (fun d j h ↦ by simp [h]) hs' he A

include hwm in
/-- The joint survival function conditional on every Borel event of the
history up to the n-th jump is the product of the exponential tails. -/
theorem measure_jumpHistory_residual_gt_of_measurable (n : ℕ)
    {A : Set (Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ))} (hA : MeasurableSet A)
    (I : Finset G.Dart) (a : G.Dart → ℝ) (ha : ∀ d, 0 ≤ a d) :
    P {ω | H ω n ∈ A ∧ ∀ d ∈ I, a d < (S ω n).residual d} =
      (∏ d ∈ I, ENNReal.ofReal (Real.exp (-(a d)))) * P {ω | H ω n ∈ A} := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert e I he ih =>
    rw [residual_survival_insert hconn hw hwm hc ρ χ hind hlaw n hA e he a (ha e),
      ih, Finset.prod_insert he, mul_assoc]

include hm in
/-- Conditional survival of the residuals for nondecreasing reinforcement. -/
theorem measure_jumpHistory_residual_gt (n : ℕ)
    {A : Set (Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ))} (hA : MeasurableSet A)
    (I : Finset G.Dart) (a : G.Dart → ℝ) (ha : ∀ d, 0 ≤ a d) :
    P {ω | H ω n ∈ A ∧ ∀ d ∈ I, a d < (S ω n).residual d} =
      (∏ d ∈ I, ENNReal.ofReal (Real.exp (-(a d)))) * P {ω | H ω n ∈ A} :=
  measure_jumpHistory_residual_gt_of_measurable
    hconn hw (measurable_weight_max_of_monotoneOn hm) hc ρ χ hind hlaw n hA I a ha

include hwm in
/-- Proposition 2.1, conditional law of the residual clocks. At every jump
number n, every finite family has the product exponential law, independently
of the history up to and including that jump. -/
theorem measure_jumpHistory_residual_of_measurable (n : ℕ)
    {A : Set (Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ))} (hA : MeasurableSet A)
    (I : Finset G.Dart) {B : Set (↥I → ℝ)} (hB : MeasurableSet B) :
    P {ω | H ω n ∈ A ∧ (fun d : I ↦ (S ω n).residual d) ∈ B} =
      Measure.pi (fun _ : I ↦ expMeasure 1) B * P {ω | H ω n ∈ A} := by
  have hx : ∀ d k, AEMeasurable (χ d k) P := fun d k ↦ (hlaw d k).aemeasurable
  have hnn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ h ↦ h.1
  have hr := (aemeasurable_skeleton_of_measurable g ρ hw hwm hc hx hnn n).2.2.2.1
  have hD := (aemeasurable_jumpHistory_of_measurable g ρ hw hwm hc hx hnn n).nullMeasurableSet_preimage hA
  exact measure_inter_pi_of_survival hr
    ((ae_residual_pos_of_measurable hconn hw hwm hc ρ P χ hind hlaw).mono fun _ h ↦ h n)
    hD (measure_jumpHistory_residual_gt_of_measurable hconn hw hwm hc ρ χ hind hlaw n hA) I hB

include hm in
/-- Conditional law of the residuals for nondecreasing reinforcement. -/
theorem measure_jumpHistory_residual (n : ℕ)
    {A : Set (Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ))} (hA : MeasurableSet A)
    (I : Finset G.Dart) {B : Set (↥I → ℝ)} (hB : MeasurableSet B) :
    P {ω | H ω n ∈ A ∧ (fun d : I ↦ (S ω n).residual d) ∈ B} =
      Measure.pi (fun _ : I ↦ expMeasure 1) B * P {ω | H ω n ∈ A} :=
  measure_jumpHistory_residual_of_measurable
    hconn hw (measurable_weight_max_of_monotoneOn hm) hc ρ χ hind hlaw n hA I hB

end NonlinearVRJP
