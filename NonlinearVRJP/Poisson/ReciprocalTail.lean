/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Tails of integrals of reciprocal powers of the weight

For Propositions 5.5 and 5.7 (paper/main.tex, lines 1121–1154 and 1435–1452),
we treat all positive integer powers p at once. In the notation of the
paper, we take p equal to three for α and two for η. Both functions are
square roots of tail integrals with the same shift by the sum of the
initial local times.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory Set

namespace NonlinearVRJP

/-- The integral of the reciprocal of the p-th power of w from t to infinity. -/
def reciprocalTail (w : ℝ → ℝ) (p : ℕ) (t : ℝ) : ℝ :=
  ∫ u in Ioi t, (w u ^ p)⁻¹

/-- The tail integrals converge to zero. In the applications below we
verify integrability on the whole admissible half-line. -/
theorem tendsto_reciprocalTail (w : ℝ → ℝ) (p : ℕ) :
    Tendsto (reciprocalTail w p) atTop (𝓝 0) :=
  tendsto_integral_Ioi_zero (f := fun u ↦ (w u ^ p)⁻¹) tendsto_id

variable {c : ℝ} {w : ℝ → ℝ} {p : ℕ} (hw : ∀ t, c ≤ t → 0 < w t)
  (hm : MonotoneOn w (Ici c)) (hC : ContinuousOn w (Ici c))
  (hint : IntegrableOn (fun u ↦ (w u)⁻¹) (Ici c)) (hp : 1 ≤ p)

include hw hC in
private lemma continuousOn_inv_weight_pow (n : ℕ) :
    ContinuousOn (fun u ↦ (w u ^ n)⁻¹) (Ici c) :=
  (hC.pow n).inv₀ fun u hu ↦ (pow_pos (hw u hu) n).ne'

include hw hm hC hint hp

/-- We bound the extra p − 1 factors by their values at c. -/
theorem integrableOn_inv_weight_pow :
    IntegrableOn (fun u ↦ (w u ^ p)⁻¹) (Ici c) := by
  refine (Integrable.const_mul hint (w c ^ (p - 1))⁻¹).mono'
    ((continuousOn_inv_weight_pow hw hC p).aestronglyMeasurable measurableSet_Ici)
    (ae_restrict_of_forall_mem measurableSet_Ici fun u hu ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos (hw u hu) p)), ← mul_inv_rev]
  apply inv_anti₀ (mul_pos (hw u hu) (pow_pos (hw c le_rfl) _))
  calc
    w u * w c ^ (p - 1) ≤ w u * w u ^ (p - 1) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hw c le_rfl).le (hm le_rfl hu hu) _) (hw u hu).le
    _ = w u ^ p := by rw [← pow_succ', Nat.sub_add_cancel hp]

/-- Continuity at c is understood from the right. -/
theorem continuousOn_reciprocalTail : ContinuousOn (reciprocalTail w p) (Ici c) :=
  ((integrableOn_inv_weight_pow hw hm hC hint hp).mono_set
    Ioi_subset_Ici_self).continuousOn_Ici_primitive_Ioi

/-- We bound the integral over a finite interval from below by its length
times the value of the integrand at its right endpoint. -/
theorem le_reciprocalTail_sub {s t : ℝ} (hs : c ≤ s) (hst : s ≤ t) :
    (t - s) / w t ^ p ≤ reciprocalTail w p s - reciprocalTail w p t := by
  have hint' := (integrableOn_inv_weight_pow hw hm hC hint hp).mono_set (Ioi_subset_Ici hs)
  rw [reciprocalTail, reciprocalTail, intervalIntegral.integral_Ioi_sub_Ioi hint' hst]
  have hf : IntervalIntegrable (fun u ↦ (w u ^ p)⁻¹) volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr (hint'.mono_set Ioc_subset_Ioi_self)
  calc
    _ = ∫ _u in s..t, (w t ^ p)⁻¹ := by
      rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]
    _ ≤ _ := by
      refine intervalIntegral.integral_mono_on hst intervalIntegrable_const hf fun u hu ↦ ?_
      have hcu := hs.trans hu.1
      exact inv_anti₀ (pow_pos (hw u hcu) p)
        (pow_le_pow_left₀ (hw u hcu).le (hm hcu (hs.trans hst) hu.2) p)

/-- The tails decrease strictly on the admissible half-line. -/
theorem strictAntiOn_reciprocalTail : StrictAntiOn (reciprocalTail w p) (Ici c) := by
  intro s hs t ht hst
  exact sub_pos.mp ((div_pos (sub_pos.mpr hst) (pow_pos (hw t ht) p)).trans_le
    (le_reciprocalTail_sub hw hm hC hint hp hs hst.le))

/-- Every tail integral starting at an admissible time is positive. -/
theorem reciprocalTail_pos {t : ℝ} (ht : c ≤ t) : 0 < reciprocalTail w p t := by
  obtain ⟨s, hs⟩ := exists_gt t
  have hcs := ht.trans hs.le
  have h0 : 0 ≤ reciprocalTail w p s := setIntegral_nonneg measurableSet_Ioi
    fun u hu ↦ (inv_pos.mpr (pow_pos (hw u (hcs.trans (le_of_lt hu))) p)).le
  exact h0.trans_lt (strictAntiOn_reciprocalTail hw hm hC hint hp ht hcs hs)

/-- For a shift a at least c we prove the properties of the square roots
in lines 1122–1123 and 1436–1438, including strict decrease. -/
theorem sqrt_reciprocalTail_add {a : ℝ} (ha : c ≤ a) :
    let f := fun t ↦ Real.sqrt (reciprocalTail w p (t + a))
    ContinuousOn f (Ici 0) ∧ StrictAntiOn f (Ici 0) ∧
      (∀ t, 0 ≤ t → 0 < f t) ∧ Tendsto f atTop (𝓝 0) := by
  have h (t : ℝ) (ht : 0 ≤ t) : c ≤ t + a := ha.trans (le_add_of_nonneg_left ht)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((continuousOn_reciprocalTail hw hm hC hint hp).comp
      (continuousOn_id.add continuousOn_const) (fun {t} ht ↦ h t ht)).sqrt
  · intro s hs t ht hst
    exact Real.sqrt_lt_sqrt (reciprocalTail_pos hw hm hC hint hp (h t ht)).le
      (strictAntiOn_reciprocalTail hw hm hC hint hp (h s hs) (h t ht)
        (add_lt_add_left hst a))
  · exact fun t ht ↦ Real.sqrt_pos.mpr (reciprocalTail_pos hw hm hC hint hp (h t ht))
  · simpa only [Real.sqrt_zero, Function.comp_apply, id_eq] using ((tendsto_reciprocalTail w p).comp
      (tendsto_atTop_add_const_right atTop a tendsto_id)).sqrt

end NonlinearVRJP
