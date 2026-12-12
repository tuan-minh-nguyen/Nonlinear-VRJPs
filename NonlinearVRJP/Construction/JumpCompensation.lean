/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.JumpDensity
public import NonlinearVRJP.Construction.SurvivalLaw

/-!
# Compensation on a single holding interval

For Proposition 5.1(a) (`paper/main.tex`, lines 882–924), we test one
directed jump against an arbitrary nonnegative measurable function of
the history and time. We integrate the density of the next jump and
apply the conditional survival probability at each observation time.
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
  (n : ℕ) (v : V) (j : G.neighborSet v)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "S" => (fun ω ↦ skeleton g w ℓ ρ (fun e k ↦ χ e k ω))
local notation "H" => (fun ω ↦ jumpHistory g w ℓ ρ (fun e k ↦ χ e k ω))
local notation "Hist" => (Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ))

include hw hc hind hlaw

include hwm in
open Classical in
/-- Joint measurability, up to a null set, of the integrand in the
compensation formula on the n-th holding interval. -/
theorem aemeasurable_jump_integrand_of_measurable {f : Hist × ℝ → ℝ≥0∞} (hf : Measurable f) :
    AEMeasurable (fun p : Ω × ℝ ↦
      if (S p.1 n).pos = v ∧ (S p.1 n).time ≤ p.2 ∧ p.2 < (S p.1 (n+1)).time then
        f (H p.1 n, p.2) * ENNReal.ofReal (w ((S p.1 n).localTime j))
      else 0) (P.prod volume) := by
  have hχ : ∀ e k, AEMeasurable (χ e k) P := fun e k ↦ (hlaw e k).aemeasurable
  have hn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ h' ↦ h'.1
  have hS := aemeasurable_skeleton_of_measurable g ρ hw hwm hc hχ hn
  have hH := aemeasurable_jumpHistory_of_measurable g ρ hw hwm hc hχ hn n
  have hr := aemeasurable_skeleton_weight_of_measurable hconn hw hwm hc ρ χ hind hlaw n j
  have hD : NullMeasurableSet {p : Ω × ℝ | (S p.1 n).pos = v ∧ (S p.1 n).time ≤ p.2 ∧
      p.2 < (S p.1 (n+1)).time} (P.prod volume) :=
    (nullMeasurableSet_eq_fun (hS n).2.1.comp_fst aemeasurable_const).inter
      ((nullMeasurableSet_le (hS n).1.comp_fst measurable_snd.aemeasurable).inter
        (nullMeasurableSet_lt measurable_snd.aemeasurable (hS (n+1)).1.comp_fst))
  have hG : AEMeasurable (fun p : Ω × ℝ ↦ (H p.1 n, p.2)) (P.prod volume) :=
    hH.comp_fst.prodMk measurable_snd.aemeasurable
  have h := (hf.comp_aemeasurable hG).mul hr.comp_fst.ennreal_ofReal
  refine (h.indicator₀ hD).congr (Eventually.of_forall fun p ↦ ?_)
  simp only [indicator, mem_ofPred_eq, Pi.mul_apply, Function.comp_apply]

include hm in
open Classical in
/-- Measurability of the integrand for nondecreasing reinforcement. -/
theorem aemeasurable_jump_integrand {f : Hist × ℝ → ℝ≥0∞} (hf : Measurable f) :
    AEMeasurable (fun p : Ω × ℝ ↦
      if (S p.1 n).pos = v ∧ (S p.1 n).time ≤ p.2 ∧ p.2 < (S p.1 (n+1)).time then
        f (H p.1 n, p.2) * ENNReal.ofReal (w ((S p.1 n).localTime j))
      else 0) (P.prod volume) :=
  aemeasurable_jump_integrand_of_measurable
    hconn hw (measurable_weight_max_of_monotoneOn hm) hc ρ χ hind hlaw n v j hf

include hwm in
open Classical in
/-- Compensation identity for a jump from v to j. The history argument
is observed at jump n. We evaluate the time argument at the next jump
on the left and integrate it up to that jump on the right. -/
theorem lintegral_jump_compensation_of_measurable {f : Hist × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, if (S ω n).pos = v ∧ (S ω (n+1)).pos = j.val then
      f (H ω n, (S ω (n+1)).time) else 0 ∂P) =
    ∫⁻ ω, ∫⁻ u : ℝ, if (S ω n).pos = v ∧ (S ω n).time ≤ u ∧ u < (S ω (n+1)).time then
      f (H ω n, u) * ENNReal.ofReal (w ((S ω n).localTime j)) else 0 ∂volume ∂P := by
  have hχ : ∀ e k, AEMeasurable (χ e k) P := fun e k ↦ (hlaw e k).aemeasurable
  have hn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ h' ↦ h'.1
  have hH := aemeasurable_jumpHistory_of_measurable g ρ hw hwm hc hχ hn n
  have hG : AEMeasurable (fun p : Ω × ℝ ↦ (H p.1 n, p.2)) (P.prod volume) :=
    hH.comp_fst.prodMk measurable_snd.aemeasurable
  let R := fun ω ↦ ∑ i : G.neighborSet v, w ((S ω n).localTime i)
  let F := fun ω (u : ℝ) ↦ f (H ω n, u) *
    (if (S ω n).pos = v ∧ (S ω n).time ≤ u then
      ENNReal.ofReal (w ((S ω n).localTime j)) *
        ENNReal.ofReal (Real.exp (-R ω * (u - (S ω n).time))) else 0)
  let K := fun ω (u : ℝ) ↦ if (S ω n).pos = v ∧ (S ω n).time ≤ u ∧ u < (S ω (n+1)).time then
      f (H ω n, u) * ENNReal.ofReal (w ((S ω n).localTime j)) else 0
  have hF : AEMeasurable (Function.uncurry F) (P.prod volume) :=
    (hf.comp_aemeasurable hG).mul (aemeasurable_jump_density_of_measurable hconn hw hwm hc ρ χ hind hlaw n v j)
  have hK : AEMeasurable (Function.uncurry K) (P.prod volume) :=
    aemeasurable_jump_integrand_of_measurable hconn hw hwm hc ρ χ hind hlaw n v j hf
  refine (lintegral_next_jump_density_of_measurable hconn hw hwm hc ρ χ hind hlaw n v j hf).trans
    ((lintegral_lintegral_swap hF).trans ((lintegral_congr ?_).trans
      (lintegral_lintegral_swap hK).symm))
  intro u
  let r := fun z : Hist ↦ w (max c ((z (Fin.last n)).2.2.1 j))
  have hr : Measurable r := hwm.comp ((measurable_pi_apply j.val).comp
    (measurable_pi_apply (Fin.last n)).snd.snd.fst)
  have he : ∀ᵐ ω ∂P, r (H ω n) = w ((S ω n).localTime j) := by
    filter_upwards [hn] with ω hω
    exact congrArg w (max_eq_right ((hc j).trans
      ((admissible_skeleton (hG := g) (ρ := ρ) hw hc hω n).2 j)))
  have htest : Measurable (fun z ↦ f (z, u) * ENNReal.ofReal (r z)) :=
    (hf.comp measurable_prodMk_right).mul hr.ennreal_ofReal
  refine (lintegral_congr_ae ?_).trans
    ((lintegral_survival_of_measurable hconn hw hwm hc ρ χ hind hlaw n v u htest).symm.trans
      (lintegral_congr_ae ?_))
  · filter_upwards [he] with ω hω
    by_cases h : (S ω n).pos = v ∧ (S ω n).time ≤ u <;>
      simp only [F, R, hω, h, and_self, ite_true, ite_false, mul_assoc, mul_zero]
  · filter_upwards [he] with ω hω
    simp only [K, hω]

include hm in
open Classical in
/-- Jump compensation for nondecreasing reinforcement. -/
theorem lintegral_jump_compensation {f : Hist × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, if (S ω n).pos = v ∧ (S ω (n+1)).pos = j.val then
      f (H ω n, (S ω (n+1)).time) else 0 ∂P) =
    ∫⁻ ω, ∫⁻ u : ℝ, if (S ω n).pos = v ∧ (S ω n).time ≤ u ∧ u < (S ω (n+1)).time then
      f (H ω n, u) * ENNReal.ofReal (w ((S ω n).localTime j)) else 0 ∂volume ∂P :=
  lintegral_jump_compensation_of_measurable
    hconn hw (measurable_weight_max_of_monotoneOn hm) hc ρ χ hind hlaw n v j hf

end NonlinearVRJP
