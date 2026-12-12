/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.JumpCompensation
import Mathlib.Tactic.Linarith

/-!
# Occupation of a cut-set during one holding interval

For Proposition 3.3 of `paper/main.tex`, lines 479–535, we measure time in
the cut-set from the value X at the start of a holding interval. We test
the jump compensation identity with the event that this time belongs to
(a,b] at the next jump. We include the part of the holding interval spent
between the two levels, even if the visit starts after level a.
-/

public section

open SimpleGraph Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace NonlinearVRJP

private theorem volume_cut_interval {s t a b : ℝ} (hst : s ≤ t) (hab : a ≤ b) (x : ℝ) :
    volume (Ico s t ∩ Ioc (a - x + s) (b - x + s)) =
      ENNReal.ofReal (max a (min b (x + (t - s))) - max a (min b x)) := by
  rw [measure_congr (Ico_ae_eq_Ioc.inter (by rfl)), Ioc_inter_Ioc, Real.volume_Ioc]
  by_cases hx : b ≤ x
  · rw [min_eq_left hx, min_eq_left (show b ≤ x + (t - s) by linarith),
      sub_self, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero]
    exact sub_nonpos.mpr ((min_le_right _ _).trans
      ((show b - x + s ≤ s by linarith).trans (le_max_left _ _)))
  by_cases ht : x + (t - s) ≤ a
  · rw [max_eq_left ((min_le_right _ _).trans ht),
      max_eq_left ((min_le_right _ _).trans (show x ≤ a by linarith)),
      sub_self, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero]
    exact sub_nonpos.mpr ((min_le_left _ _).trans
      ((show t ≤ a - x + s by linarith).trans (le_max_right _ _)))
  have hu : a ≤ min b (x + (t - s)) := le_min hab (le_of_not_ge ht)
  rw [max_eq_right hu, min_eq_right (le_of_not_ge hx)]
  congr 1
  rcases le_total a x with h | h
  · rw [max_eq_right h, max_eq_left (show a - x + s ≤ s by linarith)]
    rcases le_total t (b - x + s) with h' | h'
    · rw [min_eq_left h', min_eq_right (show x + (t - s) ≤ b by linarith)]
      linarith
    · rw [min_eq_right h', min_eq_left (show b ≤ x + (t - s) by linarith)]
      linarith
  · rw [max_eq_left h, max_eq_right (show s ≤ a - x + s by linarith)]
    rcases le_total t (b - x + s) with h' | h'
    · rw [min_eq_left h', min_eq_right (show x + (t - s) ≤ b by linarith)]
      linarith
    · rw [min_eq_right h', min_eq_left (show b ≤ x + (t - s) by linarith)]
      linarith

open Classical in
private theorem lintegral_cut_interval {s t a b : ℝ} (hst : s ≤ t) (hab : a ≤ b)
    (x : ℝ) (r : ℝ≥0∞) :
    (∫⁻ u : ℝ, if s ≤ u ∧ u < t then
      (if a < x + (u - s) ∧ x + (u - s) ≤ b then 1 else 0) * r else 0) =
      r * ENNReal.ofReal (max a (min b (x + (t - s))) - max a (min b x)) := by
  rw [← volume_cut_interval hst hab, ← lintegral_indicator_const
    (measurableSet_Ico.inter measurableSet_Ioc)]
  refine lintegral_congr fun u ↦ ?_
  have he : a < x + (u - s) ∧ x + (u - s) ≤ b ↔ u ∈ Ioc (a - x + s) (b - x + s) := by
    rw [mem_Ioc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  simp only [he, indicator, mem_inter_iff, mem_Ico]
  split_ifs <;> simp_all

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

include hw hm hc hind hlaw

open Classical in
/-- During a visit to v, the rate of jumping to a fixed neighbour j is
at least w(c). We integrate the length of the part of the visit for which
the accumulated time lies in (a,b]. Both the event D and the initial value
U of the accumulated time may depend on the history at jump n. -/
theorem cut_step_bound (n : ℕ) (v : V) (j : G.neighborSet v)
    {D : Set (Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ))}
    {U : (Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ)) → ℝ}
    (hD : MeasurableSet D) (hU : Measurable U) {a b : ℝ} (hab : a ≤ b) :
    let τ := fun ω ↦ (S ω (n+1)).time - (S ω n).time
    let X := fun ω ↦ U (H ω n)
    let A := {ω | (S ω n).pos = v ∧ H ω n ∈ D}
    w c * (∫ ω in A, max a (min b (X ω + τ ω)) - max a (min b (X ω)) ∂P) ≤
      P.real {ω | ω ∈ A ∧ (S ω (n+1)).pos = j.val ∧ a < X ω + τ ω ∧ X ω + τ ω ≤ b} := by
  intro τ X A
  let Hist := Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ)
  let E := {ω | ω ∈ A ∧ (S ω (n+1)).pos = j.val ∧ a < X ω + τ ω ∧ X ω + τ ω ≤ b}
  let L := fun ω ↦ max a (min b (X ω + τ ω)) - max a (min b (X ω))
  let T := fun z : Hist ↦ (z (Fin.last n)).1
  let Y := fun p : Hist × ℝ ↦ U p.1 + (p.2 - T p.1)
  let F := {p : Hist × ℝ | p.1 ∈ D ∧ a < Y p ∧ Y p ≤ b}
  let f := F.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hT : Measurable T := (measurable_pi_apply (Fin.last n)).fst
  have hY : Measurable Y :=
    (hU.comp measurable_fst).add (measurable_snd.sub (hT.comp measurable_fst))
  have hF : MeasurableSet F := (measurable_fst hD).inter
    ((measurableSet_lt measurable_const hY).inter (measurableSet_le hY measurable_const))
  have hf : Measurable f := measurable_const.indicator hF
  have hχ : ∀ e k, AEMeasurable (χ e k) P := fun e k ↦ (hlaw e k).aemeasurable
  have hn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ h ↦ h.1
  have hs := aemeasurable_skeleton g ρ hw hm hc hχ hn
  have hH := aemeasurable_jumpHistory g ρ hw hm hc hχ hn n
  have ht : ∀ᵐ ω ∂P, (S ω n).time ≤ (S ω (n+1)).time :=
    hn.mono fun _ hω ↦ monotone_skeleton_time hw hc hω n.le_succ
  have hA : NullMeasurableSet A P :=
    (nullMeasurableSet_eq_fun (hs n).2.1 aemeasurable_const).inter (hH.nullMeasurableSet_preimage hD)
  have hX : AEMeasurable X P := hU.comp_aemeasurable hH
  have hZ : AEMeasurable (fun ω ↦ X ω + τ ω) P := hX.add ((hs (n+1)).1.sub (hs n).1)
  have hE : NullMeasurableSet E P := hA.inter
    ((nullMeasurableSet_eq_fun (hs (n+1)).2.1 aemeasurable_const).inter
      ((nullMeasurableSet_lt aemeasurable_const hZ).inter (nullMeasurableSet_le hZ aemeasurable_const)))
  have hL : AEMeasurable L P := (aemeasurable_const.max (aemeasurable_const.min hZ)).sub
    (aemeasurable_const.max (aemeasurable_const.min hX))
  have hpos : 0 ≤ᵐ[P] L := by
    filter_upwards [ht] with ω hω
    exact sub_nonneg.mpr (max_le_max_left a (min_le_min_left b (le_add_of_nonneg_right
      (sub_nonneg.mpr hω))))
  have he : P E =
      ∫⁻ ω, A.indicator (fun z ↦ ENNReal.ofReal (w ((S z n).localTime j)) *
        ENNReal.ofReal (L z)) ω ∂P := by
    rw [← one_mul (P E), ← lintegral_indicator_const₀ hE]
    refine (lintegral_congr ?_).trans
      ((lintegral_jump_compensation hconn hw hm hc ρ χ hind hlaw n v j hf).trans
        (lintegral_congr_ae ?_))
    · intro ω
      have he : Y (H ω n, (S ω (n+1)).time) = X ω + τ ω := rfl
      simp only [E, A, f, F, indicator, mem_ofPred_eq, he]
      split_ifs <;> first | rfl | tauto
    · filter_upwards [ht] with ω hω
      have he (u : ℝ) : Y (H ω n, u) = X ω + (u - (S ω n).time) := rfl
      by_cases hv : (S ω n).pos = v
      · by_cases hd : H ω n ∈ D
        · simp only [A, hv, true_and, f, F, indicator, mem_ofPred_eq, hd, he]
          exact lintegral_cut_interval hω hab (X ω) _
        · simp [A, f, F, indicator, hd]
      · simp [A, hv]
  change w c * (∫ ω in A, L ω ∂P) ≤ (P E).toReal
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
  rw [ENNReal.ofReal_mul (hw c le_rfl).le,
    integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hpos) hL.restrict.aestronglyMeasurable, he]
  refine (mul_le_mul_of_nonneg_left ENNReal.ofReal_toReal_le zero_le).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator₀ hA]
  refine lintegral_mono_ae ?_
  filter_upwards [hn] with ω hω
  have hl : c ≤ (S ω n).localTime j :=
    (hc j).trans ((admissible_skeleton (hG := g) (ρ := ρ) hw hc hω n).2 j)
  by_cases h : ω ∈ A
  · rw [indicator_of_mem h, indicator_of_mem h]
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hl) hl)) zero_le
  · simp [h]

end NonlinearVRJP
