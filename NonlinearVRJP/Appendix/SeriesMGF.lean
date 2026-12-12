/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The exponential moment in Lemma B.3

For the weighted exponential series in `paper/main.tex`, lines 2395–2437, we write
`r` for the rate, `c` for the initial argument of the weight `w`, and `y` for the
parameter of the exponential moment. We express the proposed moment as a function
of the elapsed time `t` in the rate-one process.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace NonlinearVRJP

/-- The expression for the exponential moment after time `t` in Lemma B.3. -/
noncomputable def seriesMGF (w : ℝ → ℝ) (c r y t : ℝ) : ℝ :=
  Real.exp (∫ u in Ioi t, y / (w (c + r⁻¹ * u) - y))

theorem seriesMGF_pos (w : ℝ → ℝ) (c r y t : ℝ) : 0 < seriesMGF w c r y t :=
  Real.exp_pos _

theorem measurable_seriesMGF {w : ℝ → ℝ} (hw : Measurable w) (c r y : ℝ) :
    Measurable (seriesMGF w c r y) := by
  let f := fun u ↦ y / (w (c + r⁻¹ * u) - y)
  have hf : Measurable f := by unfold f; fun_prop
  have hm : StronglyMeasurable (fun p : ℝ × ℝ ↦ (Ioi p.1).indicator f p.2) :=
    ((hf.comp measurable_snd).indicator
      (measurableSet_lt measurable_fst measurable_snd)).stronglyMeasurable
  have hi := hm.integral_prod_right' (ν := volume)
  simpa only [integral_indicator measurableSet_Ioi] using! hi.measurable.exp

theorem tendsto_seriesMGF (w : ℝ → ℝ) (c r y : ℝ) :
    Tendsto (seriesMGF w c r y) atTop (𝓝 1) := by
  simpa only [Real.exp_zero] using!
    (tendsto_integral_Ioi_zero (μ := volume)
      (f := fun u : ℝ ↦ y / (w (c + r⁻¹ * u) - y)) (tendsto_id (α := ℝ))).rexp

private theorem preimage_add_Ioi (c : ℝ) : (fun u ↦ c + u) ⁻¹' Ioi c = Ioi 0 := by
  ext u
  simp

theorem seriesMGF_zero (w : ℝ → ℝ) (c : ℝ) {r : ℝ} (hr : 0 < r) (y : ℝ) :
    seriesMGF w c r y 0 = Real.exp (r * y * ∫ x in Ioi c, 1 / (w x - y)) := by
  let f := fun x ↦ 1 / (w x - y)
  have h := (measurePreserving_add_left volume c).setIntegral_preimage_emb
    (Homeomorph.addLeft c).measurableEmbedding f (Ioi c)
  rw [preimage_add_Ioi] at h
  unfold seriesMGF
  congr 1
  calc
    _ = y * ∫ u in Ioi (0 : ℝ), f (c + r⁻¹ * u) := by
      rw [← integral_const_mul]
      simp [f, div_eq_mul_inv]
    _ = _ := by
      rw [integral_comp_mul_left_Ioi (fun x ↦ f (c + x)) 0 (inv_pos.mpr hr),
        mul_zero, inv_inv, smul_eq_mul, h]
      ring

variable {w : ℝ → ℝ} {c r y b : ℝ}

theorem integrableOn_seriesMGF_exponent (hr : 0 < r) (hw : Measurable w)
    (hb : 0 < b) (hy : y < b) (hwb : ∀ x ∈ Ici c, b ≤ w x)
    (hwi : IntegrableOn (fun x ↦ 1 / w x) (Ioi c)) :
    IntegrableOn (fun u ↦ y / (w (c + r⁻¹ * u) - y)) (Ioi (0 : ℝ)) := by
  let g := fun x ↦ y / (w x - y)
  have hg : IntegrableOn g (Ioi c) := by
    apply (hwi.const_mul (|y| * (1 + |y| / (b - y)))).mono'
    · have hm : Measurable g := by unfold g; fun_prop
      exact hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hwx := hwb x (le_of_lt hx)
    have hp := hb.trans_le hwx
    have hby := sub_pos.mpr hy
    have hpy := sub_pos.mpr (hy.trans_le hwx)
    have hfrac : w x / (w x - y) ≤ 1 + |y| / (b - y) := by
      calc
        _ = 1 + y / (w x - y) := by field_simp; ring
        _ ≤ _ := add_le_add_right ((div_le_div_of_nonneg_right (le_abs_self _) hpy.le).trans
          (div_le_div_of_nonneg_left (abs_nonneg _) hby (sub_le_sub_right hwx y))) 1
    change ‖y / (w x - y)‖ ≤ _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpy]
    calc
      _ = |y| * (w x / (w x - y)) * (1 / w x) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfrac (abs_nonneg _)) (by positivity)
  have h := ((measurePreserving_add_left volume c).integrableOn_comp_preimage
    (Homeomorph.addLeft c).measurableEmbedding).mpr hg
  rw [preimage_add_Ioi] at h
  apply (integrableOn_Ioi_comp_mul_left_iff (fun x ↦ g (c + x)) 0 (inv_pos.mpr hr)).mpr
  rw [mul_zero]
  exact h

theorem seriesMGF_bounds (hr : 0 < r) (hw : Measurable w)
    (hb : 0 < b) (hy : y < b) (hwb : ∀ x ∈ Ici c, b ≤ w x)
    (hwi : IntegrableOn (fun x ↦ 1 / w x) (Ioi c)) :
    ∃ a d : ℝ, 0 < a ∧ ∀ t ≥ 0, a ≤ seriesMGF w c r y t ∧ seriesMGF w c r y t ≤ d := by
  let f := fun u ↦ y / (w (c + r⁻¹ * u) - y)
  have hf : IntegrableOn f (Ioi (0 : ℝ)) := integrableOn_seriesMGF_exponent hr hw hb hy hwb hwi
  let C := ∫ u in Ioi (0 : ℝ), ‖f u‖
  refine ⟨Real.exp (-C), Real.exp C, Real.exp_pos _, fun t ht ↦ ?_⟩
  have h : |∫ u in Ioi t, f u| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_set hf.norm (ae_of_all _ fun u ↦ norm_nonneg _)
        (ae_of_all _ fun _ hu ↦ Ioi_subset_Ioi ht hu))
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp h).1, Real.exp_le_exp.mpr (abs_le.mp h).2⟩

end NonlinearVRJP
