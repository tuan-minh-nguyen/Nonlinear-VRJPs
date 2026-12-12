/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.SignedIntegral
import NonlinearVRJP.Construction.JumpCompensation

/-!
# Compensated jump increments

For Proposition 5.1(a) (`paper/main.tex`, lines 882–888), we compensate
a signed increment at the next jump to a specified neighbour. We need
only a bound on the increment at the actual jump.
-/

public section

open SimpleGraph Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace NonlinearVRJP

variable {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Nontrivial V] [DecidableEq V] [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [G.LocallyFinite] {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t)
  (hm : MonotoneOn w (Ici c)) (hc : ∀ v, c ≤ ℓ v)
  (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "S" => (fun ω ↦ skeleton g w ℓ ρ (fun e k ↦ χ e k ω))
local notation "H" => (fun ω ↦ jumpHistory g w ℓ ρ (fun e k ↦ χ e k ω))

include hw hm hc hind hlaw

open Classical in
/-- Compensation of a signed function of the jump history and the next
jump time, separately for every possible outgoing edge. -/
theorem integral_jump_compensation (n : ℕ) (v : V) (j : G.neighborSet v)
    {f : ((Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ)) × ℝ) → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᵐ ω ∂P, |f (H ω n, (S ω (n+1)).time)| ≤ C) :
    let D := fun ω ↦
      (if (S ω n).pos = v ∧ (S ω (n+1)).pos = j.val then f (H ω n, (S ω (n+1)).time) else 0) -
        ∫ u : ℝ, if (S ω n).pos = v ∧ (S ω n).time ≤ u ∧ u < (S ω (n+1)).time then
          f (H ω n, u) * w ((S ω n).localTime j) else 0
    Integrable D P ∧ (∫ ω, D ω ∂P) = 0 := by
  let B := {ω | (S ω n).pos = v ∧ (S ω (n+1)).pos = j.val}
  let J := B.indicator (fun ω ↦ f (H ω n, (S ω (n+1)).time))
  let U := {z : Ω × ℝ | (S z.1 n).pos = v ∧ (S z.1 n).time ≤ z.2 ∧ z.2 < (S z.1 (n+1)).time}
  let F := U.indicator (fun z ↦ f (H z.1 n, z.2) * w ((S z.1 n).localTime j))
  have hn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ q ↦ q.1
  have hx : ∀ e k, AEMeasurable (χ e k) P := fun e k ↦ (hlaw e k).aemeasurable
  have hs := aemeasurable_skeleton g ρ hw hm hc hx hn
  have hH := aemeasurable_jumpHistory g ρ hw hm hc hx hn n
  have hB : NullMeasurableSet B P := ((hs n).2.1.eq_const v).setOf.inter
    ((hs (n+1)).2.1.eq_const j.val).setOf
  have hJ : Integrable J P := by
    refine Integrable.of_bound ((hf.comp_aemeasurable
      (hH.prodMk (hs (n+1)).1)).indicator₀ hB).aestronglyMeasurable C ?_
    filter_upwards [hb] with ω hω
    unfold J
    by_cases h : ω ∈ B
    · rw [indicator_of_mem h, Real.norm_eq_abs]
      exact hω
    · rw [indicator_of_notMem h, norm_zero]
      exact hC
  have hfst : QuasiMeasurePreserving Prod.fst (P.prod (volume : Measure ℝ)) P :=
    Measure.quasiMeasurePreserving_fst
  have hU : NullMeasurableSet U (P.prod volume) :=
    (((hs n).2.1.comp_quasiMeasurePreserving hfst).eq_const v).setOf.inter
      ((nullMeasurableSet_le ((hs n).1.comp_quasiMeasurePreserving hfst)
        measurable_snd.aemeasurable).inter (nullMeasurableSet_lt measurable_snd.aemeasurable
          ((hs (n+1)).1.comp_quasiMeasurePreserving hfst)))
  have hl : ∀ᵐ ω ∂P, c ≤ (S ω n).localTime j :=
    hn.mono fun _ hω ↦ (hc _).trans ((admissible_skeleton hw hc hω n).2 _)
  have hr := aemeasurable_skeleton_weight hconn hw hm hc ρ χ hind hlaw n j
  have hF : AEMeasurable F (P.prod volume) := by
    exact ((hf.comp_aemeasurable ((hH.comp_quasiMeasurePreserving hfst).prodMk
      measurable_snd.aemeasurable)).mul (hr.comp_quasiMeasurePreserving hfst)).indicator₀ hU
  intro D
  have hd : D = fun ω ↦ J ω - ∫ u : ℝ, F (ω, u) := by
    funext ω
    simp only [D, J, B, F, U, Set.indicator, mem_ofPred_eq]
    refine congrArg₂ (· - ·) ?_ (integral_congr_ae (Eventually.of_forall fun u ↦ ?_))
    · split_ifs <;> rfl
    · dsimp only
  rw [hd]
  refine integral_sub_eq_zero_of_compensation hJ hF ?_
  intro p hp hz hmul
  refine Eq.trans ?_ ((lintegral_jump_compensation hconn hw hm hc ρ χ hind hlaw n v j
    (hp.comp hf).ennreal_ofReal).trans ?_)
  · apply lintegral_congr
    intro ω
    simp only [J, B, indicator, mem_ofPred_eq, Function.comp_apply]
    split <;> simp [hz]
  · refine lintegral_congr_ae ?_
    filter_upwards [hl] with ω hω
    refine lintegral_congr fun u ↦ ?_
    simp only [F, U, indicator, mem_ofPred_eq, Function.comp_apply]
    split
    · rw [hmul _ _ (hw _ hω).le, ENNReal.ofReal_mul' (hw _ hω).le]
    · simp [hz]

end NonlinearVRJP
