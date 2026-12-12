/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.JumpBounds
public import NonlinearVRJP.Poisson.JumpMeasurability
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

/-!
# Conditional second moments of jumps

We prove the conditional inequality in condition (v) of Proposition 4.1
for the two processes in Propositions 5.5 and 5.7 (`paper/main.tex`,
lines 646–650, 1254–1266 and 1575–1586). We allow any random time T
with T ≥ t almost surely, including T = ∞. We may condition on any
σ-algebra with respect to which the two local times at t are measurable
up to null sets.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph

namespace NonlinearVRJP

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]


/-- We multiply the squared bound by the indicator of the event on which
the jump is observed before conditioning. -/
private lemma condExp_indicator_sq_le {A : Set Ω} (hA : NullMeasurableSet A P)
    (hm : m ≤ mΩ) {Z B : Ω → ℝ} (hZ : AEMeasurable Z P) (hB : AEStronglyMeasurable[m] B P)
    {C : ℝ} (hC : ∀ᵐ ω ∂P, B ω ≤ C) (h : ∀ᵐ ω ∂P, ω ∈ A → |Z ω| ≤ B ω) :
    ∀ᵐ ω ∂P, (P[A.indicator (fun x ↦ Z x ^ 2) | m]) ω ≤
      B ω ^ 2 * (P[A.indicator (fun _ ↦ (1 : ℝ)) | m]) ω := by
  let I := A.indicator (fun _ ↦ (1 : ℝ))
  let Y := A.indicator (fun x ↦ Z x ^ 2)
  have hI : Integrable I P := (integrable_const _).indicator₀ hA
  have hYP : Y ≤ᵐ[P] B ^ 2 * I := by
    filter_upwards [h] with ω hω
    simp only [Y, I, Pi.mul_apply, Pi.pow_apply]
    by_cases hω' : ω ∈ A
    · rw [indicator_of_mem hω', indicator_of_mem hω', mul_one]
      exact sq_le_sq.mpr ((hω hω').trans (le_abs_self _))
    · rw [indicator_of_notMem hω', indicator_of_notMem hω', mul_zero]
  have hBI : Integrable (B ^ 2 * I) P := by
    refine (integrable_const (C ^ 2)).mono' (((hB.mono hm).pow 2).mul hI.aestronglyMeasurable) ?_
    filter_upwards [h, hC] with ω hω hCω
    simp only [I, Pi.mul_apply, Pi.pow_apply, Real.norm_eq_abs]
    by_cases hω' : ω ∈ A
    · rw [indicator_of_mem hω', mul_one, abs_sq]
      exact pow_le_pow_left₀ ((abs_nonneg _).trans (hω hω')) hCω _
    · rw [indicator_of_notMem hω', mul_zero, abs_zero]
      exact sq_nonneg _
  have hY : Integrable Y P := by
    refine hBI.mono' (((hZ.pow_const (2 : ℕ)).indicator₀ hA).aestronglyMeasurable) ?_
    filter_upwards [hYP] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact hω
    exact indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
  exact (condExp_mono hY hBI hYP).trans_eq
    (condExp_mul_of_aestronglyMeasurable_left (hB.pow 2) hBI hI)

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
  {G : SimpleGraph V} [G.LocallyFinite] [DecidableRel G.Adj]
  {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c))
  (hc : ∀ v, c ≤ ℓ v) (hC : ContDiffOn ℝ 1 w (Ici c))
  (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ) (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)
  {i j : V} {t : ℝ} {T : Ω → WithTop ℝ}

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "Y" => (fun ω e k ↦ χ e k ω)
local notation "M" => (fun ω ↦ compensatedPhi g c w ℓ ρ (Y ω))
local notation "L" => (fun ω ↦ localTime g w ℓ ρ (Y ω))

include hw hm hc hC hind hlaw

private lemma condExp_sq_jumpAt_le (ht : 0 ≤ t) (hT : AEMeasurable T P)
    (hle : ∀ᵐ ω ∂P, (t : WithTop ℝ) ≤ T ω) (hm' : m ≤ mΩ)
    (hi : AEStronglyMeasurable[m] (fun ω ↦ L ω i t) P)
    (hj : AEStronglyMeasurable[m] (fun ω ↦ L ω j t) P)
    (F : ℝ × ℝ → ℝ) (hF : Measurable F) {K : ℝ}
    (hK : ∀ x y, w c ≤ x → w c ≤ y → F (x,y) ≤ K)
    (h : ∀ᵐ ω ∂P, ∀ s, t ≤ s → |jumpAt (M ω i j) s| ≤ F (w (L ω i t), w (L ω j t))) :
    let A := {ω | T ω < ⊤}
    ∀ᵐ ω ∂P, (P[A.indicator (fun x ↦ jumpAt (M x i j) ((T x).untopD 0) ^ 2) | m]) ω ≤
      F (w (L ω i t), w (L ω j t)) ^ 2 * (P[A.indicator (fun _ ↦ (1 : ℝ)) | m]) ω := by
  have hmin : ∀ᵐ ω ∂P, ∀ v, c ≤ L ω v t := by
    filter_upwards [ae_clock_regular hconn P χ hind hlaw] with ω hω
    exact fun v ↦ (hc v).trans (localTime_mem_Icc hw hc hω.1 v ht).1
  have hR (v : V) (hv : AEStronglyMeasurable[m] (fun ω ↦ L ω v t) P) :
      AEStronglyMeasurable[m] (fun ω ↦ w (L ω v t)) P := by
    have hh : Continuous (fun x ↦ w (max c x)) :=
      hC.continuousOn.comp_continuous (continuous_const.max continuous_id) (fun _ ↦ le_max_left _ _)
    refine (hh.comp_aestronglyMeasurable hv).congr ?_
    filter_upwards [hmin] with ω hω
    exact congrArg w (max_eq_right (hω v))
  have hB : AEStronglyMeasurable[m] (fun ω ↦ F (w (L ω i t), w (L ω j t))) P := by
    have hR' := (hR i hi).prodMk (hR j hj)
    refine (hF.comp hR'.stronglyMeasurable_mk.measurable).aestronglyMeasurable.congr ?_
    filter_upwards [hR'.ae_eq_mk] with ω hω
    exact congrArg F hω.symm
  refine condExp_indicator_sq_le (nullMeasurableSet_lt hT aemeasurable_const) hm'
    (aemeasurable_jumpAt_compensatedPhi hconn hw hm hc hC ρ P χ hind hlaw i j
      ((WithTop.measurable_untopD 0).comp_aemeasurable hT)) hB (C := K) ?_ ?_
  · filter_upwards [hmin] with ω hω
    exact hK _ _ (hm le_rfl (hω i) (hω i)) (hm le_rfl (hω j) (hω j))
  · filter_upwards [h, hle] with ω hω hleω
    intro hω'
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (WithTop.lt_top_iff_ne_top.mp hω')
    refine hω _ ?_
    rw [← hs, WithTop.untopD_coe]
    rw [← hs, WithTop.coe_le_coe] at hleω
    exact hleω

/-- The conditional inequality in Proposition 5.5 with constant one. -/
theorem condExp_sq_jumpAt_le_of_adj (hij : G.Adj i j) (ht : 0 ≤ t) (hT : AEMeasurable T P)
    (hle : ∀ᵐ ω ∂P, (t : WithTop ℝ) ≤ T ω) (hm' : m ≤ mΩ)
    (hi : AEStronglyMeasurable[m] (fun ω ↦ L ω i t) P)
    (hj : AEStronglyMeasurable[m] (fun ω ↦ L ω j t) P) :
    let A := {ω | T ω < ⊤}
    ∀ᵐ ω ∂P, (P[A.indicator (fun x ↦ jumpAt (M x i j) ((T x).untopD 0) ^ 2) | m]) ω ≤
      (1 / (w (L ω i t) * w (L ω j t))) ^ 2 * (P[A.indicator (fun _ ↦ (1 : ℝ)) | m]) ω := by
  refine condExp_sq_jumpAt_le hconn hw hm hc hC ρ χ hind hlaw ht hT hle hm' hi hj
    (fun z ↦ 1 / (z.1 * z.2)) (measurable_const.div (measurable_fst.mul measurable_snd))
    (K := 1 / (w c * w c)) ?_ ?_
  · intro x y hx hy
    have hp := hw _ le_rfl
    exact one_div_le_one_div_of_le (mul_pos hp hp) (mul_le_mul hx hy hp.le (hp.le.trans hx))
  filter_upwards [ae_clock_regular hconn P χ hind hlaw,
    ae_tendsto_skeleton_time_of_finite hconn hw hm hc ρ P χ hind hlaw] with ω hω htω
  exact fun _ hs ↦ abs_jumpAt_le_of_adj hconn hw hm hc hω.1 hC htω hij ht hs

/-- The conditional inequality in Proposition 5.7 holds for the original
process without stopping at the first violation of an occupation bound. -/
theorem condExp_sq_jumpAt_le_of_dist_eq_two (hij : G.dist i j = 2) (ht : 0 ≤ t)
    (hT : AEMeasurable T P) (hle : ∀ᵐ ω ∂P, (t : WithTop ℝ) ≤ T ω) (hm' : m ≤ mΩ)
    (hi : AEStronglyMeasurable[m] (fun ω ↦ L ω i t) P)
    (hj : AEStronglyMeasurable[m] (fun ω ↦ L ω j t) P) :
    let A := {ω | T ω < ⊤}
    ∀ᵐ ω ∂P, (P[A.indicator (fun x ↦ jumpAt (M x i j) ((T x).untopD 0) ^ 2) | m]) ω ≤
      (2 / (w c * min (w (L ω i t)) (w (L ω j t)))) ^ 2 *
        (P[A.indicator (fun _ ↦ (1 : ℝ)) | m]) ω := by
  refine condExp_sq_jumpAt_le hconn hw hm hc hC ρ χ hind hlaw ht hT hle hm' hi hj
    (fun z ↦ 2 / (w c * min z.1 z.2))
    (measurable_const.div (measurable_const.mul (measurable_fst.min measurable_snd)))
    (K := 2 / (w c * w c)) ?_ ?_
  · intro x y hx hy
    have hp := hw _ le_rfl
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hp hp)
      (mul_le_mul_of_nonneg_left (le_min hx hy) hp.le)
  filter_upwards [ae_clock_regular hconn P χ hind hlaw,
    ae_tendsto_skeleton_time_of_finite hconn hw hm hc ρ P χ hind hlaw] with ω hω htω
  exact fun _ hs ↦ abs_jumpAt_le_of_dist_eq_two hconn hw hm hc hω.1 hC htω hij ht hs

end NonlinearVRJP
