/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.ReciprocalTail

/-!
# Upper bounds by a shifted tail integral

For the upper estimates in Propositions 5.5 and 5.7 (paper/main.tex,
lines 1123–1129 and 1460–1464), we integrate a pointwise bound by a
constant times the reciprocal of the p-th power of the shifted weight.
We allow an arbitrary shift a provided the shifted interval is in the
domain of the weight.
-/

public section

open MeasureTheory Set

namespace NonlinearVRJP

variable {c t a B : ℝ} {w f : ℝ → ℝ} {p : ℕ}

/-- We translate the half-line of integration by a. -/
theorem integral_inv_weight_pow_add (w : ℝ → ℝ) (p : ℕ) (t a : ℝ) :
    (∫ u in Ioi t, (w (u + a) ^ p)⁻¹) = reciprocalTail w p (t + a) := by
  have he : MeasurableEmbedding (fun u : ℝ ↦ u + a) :=
    (MeasurableEquiv.addRight a).measurableEmbedding
  have hs : (fun u ↦ u + a) ⁻¹' Ioi (t + a) = Ioi t := by ext; simp
  have h := (measurePreserving_add_right volume a).setIntegral_preimage_emb he
    (fun u ↦ (w u ^ p)⁻¹) (Ioi (t + a))
  rw [hs] at h
  exact h

theorem integrableOn_inv_weight_pow_add (hw : ∀ u, c ≤ u → 0 < w u)
    (hm : MonotoneOn w (Ici c)) (hC : ContinuousOn w (Ici c))
    (hint : IntegrableOn (fun u ↦ (w u)⁻¹) (Ici c)) (hp : 1 ≤ p) (hta : c ≤ t + a) :
    IntegrableOn (fun u ↦ (w (u + a) ^ p)⁻¹) (Ioi t) := by
  have he : MeasurableEmbedding (fun u : ℝ ↦ u + a) :=
    (MeasurableEquiv.addRight a).measurableEmbedding
  have hs : (fun u ↦ u + a) ⁻¹' Ioi (t + a) = Ioi t := by ext; simp
  have hi := ((measurePreserving_add_right volume a).integrableOn_comp_preimage he).mpr
    ((integrableOn_inv_weight_pow hw hm hC hint hp).mono_set (Ioi_subset_Ici hta))
  rw [hs] at hi
  exact hi

/-- We prove integrability as well as the upper bound, so the tail integral
of f is finite. -/
theorem integral_le_mul_reciprocalTail (hw : ∀ u, c ≤ u → 0 < w u)
    (hm : MonotoneOn w (Ici c)) (hC : ContinuousOn w (Ici c))
    (hint : IntegrableOn (fun u ↦ (w u)⁻¹) (Ici c)) (hp : 1 ≤ p)
    (hta : c ≤ t + a) (hB : 0 < B) (hmeas : AEStronglyMeasurable f (volume.restrict (Ioi t)))
    (hle : ∀ u, t < u → 0 ≤ f u ∧ f u ≤ B / w (u + a) ^ p) :
    IntegrableOn f (Ioi t) ∧ (∫ u in Ioi t, f u) ≤ B * reciprocalTail w p (t + a) := by
  have hi := integrableOn_inv_weight_pow_add hw hm hC hint hp hta
  have hg : IntegrableOn (fun u ↦ B * (w (u + a) ^ p)⁻¹) (Ioi t) :=
    Integrable.const_mul hi B
  have hfg (u : ℝ) (hu : t < u) : f u ≤ B * (w (u + a) ^ p)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (hle u hu).2
  have hf : IntegrableOn f (Ioi t) := by
    refine Integrable.mono hg hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
    have hp' := hw (u + a) (hta.trans (add_le_add_left (le_of_lt hu) a))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hle u hu).1,
      abs_of_pos (mul_pos hB (inv_pos.mpr (pow_pos hp' p)))]
    exact hfg u hu
  refine ⟨hf, (setIntegral_mono_on hf hg measurableSet_Ioi hfg).trans_eq ?_⟩
  rw [integral_const_mul, integral_inv_weight_pow_add]

end NonlinearVRJP
