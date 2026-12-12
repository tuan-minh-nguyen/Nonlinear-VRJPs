/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.CutExit
import NonlinearVRJP.Localisation.CutIncrements
import Mathlib.Tactic.Linarith

/-!
# Summation over the cut-set

For Proposition 3.3 of `paper/main.tex`, lines 471–535, we choose one neighbour in
the upper set for every vertex of the cut-set. Up to first entry we bound the expected
time spent between any two levels by the probability of entry in that interval,
divided by the lower rate.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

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
local notation "x" => (fun n ω ↦ SkeletonState.pos (S ω n))

include hw hm hc hind hlaw

open Classical in
theorem cut_occupation_step (W : Set V) (C : Finset V)
    (hC : ∀ v ∈ C, ∃ j : G.neighborSet v, j.val ∈ W)
    (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    let E := firstEntry x W
    let U := fun m ω ↦ ∑ v ∈ C, ((S ω m).localTime v - ℓ v)
    w c * (∫ ω in {ω | ∀ m ≤ n, ω ∉ E m},
      max a (min b (U (n+1) ω)) - max a (min b (U n ω)) ∂P) ≤
      P.real (E (n+1) ∩ {ω | a < U (n+1) ω ∧ U (n+1) ω ≤ b}) := by
  intro E U
  let A := {ω | ∀ m ≤ n, ω ∉ E m}
  let Hist := Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ)
  let D := {z : Hist | ∀ m, (z m).2.1 ∉ W}
  let F := fun z : Hist ↦ ∑ v ∈ C, ((z (Fin.last n)).2.2.1 v - ℓ v)
  have hD : MeasurableSet D := by
    simp only [D, Set.ofPred_forall]
    exact MeasurableSet.iInter fun m ↦
      ((measurable_pi_apply m).snd.fst W.to_countable.measurableSet).compl
  have hF : Measurable F := by
    unfold F
    fun_prop
  have hA (ω) : ω ∈ A ↔ H ω n ∈ D := by
    rw [show ω ∈ A ↔ _ from no_firstEntry x W n ω]
    exact ⟨fun h i ↦ h i.val (Nat.le_of_lt_succ i.isLt),
      fun h i hi ↦ h ⟨i, Nat.lt_succ_of_le hi⟩⟩
  have hn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ h ↦ h.1
  have hS := aemeasurable_skeleton g ρ hw hm hc (fun e k ↦ (hlaw e k).aemeasurable) hn
  have hx (m : ℕ) : AEMeasurable (x m) P := (hS m).2.1
  have hU (m : ℕ) : AEMeasurable (U m) P := Finset.aemeasurable_fun_sum _ fun v _ ↦
    ((hS m).2.2.1 v).sub aemeasurable_const
  have hE (m : ℕ) : NullMeasurableSet (E m) P := nullMeasurableSet_firstEntry hx W m
  have ha' : NullMeasurableSet A P := by
    simp only [A, Set.ofPred_forall]
    exact NullMeasurableSet.iInter fun m ↦ NullMeasurableSet.iInter fun _ ↦ (hE m).compl
  have hb' := (hE (n+1)).inter ((nullMeasurableSet_lt (aemeasurable_const (b := a))
      (hU (n+1))).inter (nullMeasurableSet_le (hU (n+1)) (aemeasurable_const (b := b))))
  have hinc (ω) : U (n+1) ω = U n ω +
      if x n ω ∈ C then (S ω (n+1)).time - (S ω n).time else 0 :=
    cut_increment g w ℓ ρ (fun e k ↦ χ e k ω) C n
  refine integral_cut_partition (X := x n) C
    (fun v ↦ (hx n).nullMeasurableSet_preimage (measurableSet_singleton v)) ha' hb'
    (integrable_cut_difference ha hab (hU n) (hU (n+1))) ?_ ?_
  · intro ω h
    rw [hinc ω, ite_eq_right h, add_zero, sub_self]
  intro v hv
  obtain ⟨j, hj⟩ := hC v hv
  have hh := cut_step_bound hconn hw hm hc ρ χ hind hlaw n v j hD hF hab
  let J := {ω | x n ω = v ∧ H ω n ∈ D}
  have heq : {ω | x n ω = v ∧ ω ∈ A} = J := by ext ω; simp [J, hA]
  rw [heq]
  have hJ : NullMeasurableSet J P := heq ▸
    ((hx n).nullMeasurableSet_preimage (measurableSet_singleton v)).inter ha'
  have he (ω) (h : ω ∈ J) :
      U (n+1) ω = F (H ω n) + ((S ω (n+1)).time - (S ω n).time) := by
    rw [hinc ω, ite_eq_left (show x n ω ∈ C by rw [h.1]; exact hv)]
    rfl
  refine le_trans (b := w c * (∫ ω in J,
    max a (min b (F (H ω n) + ((S ω (n+1)).time - (S ω n).time))) -
      max a (min b (F (H ω n))) ∂P)) ?_ (hh.trans (measureReal_mono ?_))
  · refine le_of_eq (congrArg (w c * ·) (integral_congr_ae ?_))
    filter_upwards [ae_restrict_mem₀ hJ] with ω h
    rw [he ω h]
    rfl
  · rintro ω ⟨h, he', hu⟩
    refine ⟨h.1, ⟨?_, ?_⟩, ?_⟩
    · change (S ω (n+1)).pos ∈ W
      rw [he']
      exact hj
    · exact fun m hm' ↦ (no_firstEntry x W n ω).mp ((hA ω).mpr h.2) m (Nat.le_of_lt_succ hm')
    · change a < U (n+1) ω ∧ U (n+1) ω ≤ b
      rw [he ω h]
      exact hu

end NonlinearVRJP
