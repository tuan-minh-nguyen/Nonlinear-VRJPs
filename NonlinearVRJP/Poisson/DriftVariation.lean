/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import NonlinearVRJP.Construction.Occupation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv


/-!
# Total variation of a time integral

For the finite variation estimates in Propositions 5.5 and 5.7
(`paper/main.tex`, lines 1208–1246 and 1530–1560), we sum the bounds
over arbitrary partitions. At each vertex we integrate the derivative
of the negative reciprocal of the weight with respect to local time.
-/

public section

open Set Filter Finset MeasureTheory

namespace NonlinearVRJP

/-- A uniform bound on the integrals of the absolute value controls
the variation on the unbounded interval. -/
theorem eVariationOn_integral_le {t B : ℝ} {f : ℝ → ℝ}
    (ht : 0 ≤ t) (hf : ∀ s, 0 ≤ s → IntervalIntegrable f volume 0 s)
    (hb : ∀ s, t ≤ s → (∫ u in t..s, |f u|) ≤ B) :
    eVariationOn (fun s ↦ ∫ u in (0 : ℝ)..s, f u) (Ioi t) ≤ ENNReal.ofReal B := by
  apply iSup_le
  rintro ⟨n, ⟨u, hu, hmem⟩⟩
  have ht' (i : ℕ) : t ≤ u i := (hmem i : t < u i).le
  have hi (i) := hf (u i) (ht.trans (ht' i))
  have ha (i) := (hf t ht).abs.symm.trans (hi i).abs
  simp only [edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  let F (i : ℕ) := ∫ x in t..u i, |f x|
  calc
    _ ≤ ∑ i ∈ range n, (F (i+1) - F i) := by
      refine sum_le_sum fun i _ ↦ ?_
      unfold F
      rw [intervalIntegral.integral_interval_sub_left (hi (i+1)) (hi i),
        intervalIntegral.integral_interval_sub_left (ha (i+1)) (ha i)]
      exact intervalIntegral.abs_integral_le_integral_abs (hu (Nat.le_succ i))
    _ = F n - F 0 := sum_range_sub F n
    _ ≤ B := (sub_le_self _ (intervalIntegral.integral_nonneg (ht' 0)
      (fun _ _ ↦ abs_nonneg _))).trans (hb _ (ht' n))

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] [DecidableEq V]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {w : ℝ → ℝ} {c : ℝ} {ℓ : V → ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ}


local notation "L" => localTime hG w ℓ ρ χ
local notation "X" => position hG w ℓ ρ χ
local notation "D" => (fun x ↦ derivWithin w (Ici c) x / w x ^ 2)

variable (hw : ∀ t, c ≤ t → 0 < w t) (hC : ContDiffOn ℝ 1 w (Ici c))

include hw hC

private lemma continuousOn_weight_deriv_div_sq : ContinuousOn D (Ici c) :=
  (hC.continuousOn_derivWithin (uniqueDiffOn_Ici c) le_rfl).div
    (hC.continuousOn.pow 2) (fun x hx ↦ (pow_pos (hw x hx) 2).ne')

private lemma integral_weight_deriv_div_sq {a b : ℝ} (ha : c ≤ a) (hab : a ≤ b) :
    (∫ x in a..b, D x) = (w a)⁻¹ - (w b)⁻¹ := by
  have hs : Icc a b ⊆ Ici c := fun _ h ↦ ha.trans h.1
  have hc := (hC.continuousOn.inv₀ fun x hx ↦ (hw x hx).ne').neg
  rw [← neg_sub_neg (w b)⁻¹ (w a)⁻¹]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun x ↦ -(w x)⁻¹) hab (hc.mono hs) ?_
    (((continuousOn_weight_deriv_div_sq hw hC).mono hs).intervalIntegrable_of_Icc hab)
  intro x hx
  have hx' := ha.trans_lt hx.1
  have hd := (hC.differentiableOn one_ne_zero x hx'.le).hasDerivWithinAt.hasDerivAt
    (Ici_mem_nhds hx')
  simpa only [neg_div, neg_neg, Pi.inv_def, Pi.neg_def] using (hd.inv (hw x hx'.le).ne').neg

variable (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e n, 0 ≤ χ e n)
  (htend : Tendsto (fun n ↦ (skeleton hG w ℓ ρ χ n).time) atTop atTop)

include hc hχ htend

private lemma integral_occupation_deriv_div_sq (i : V) {t s : ℝ} (ht : 0 ≤ t) (hs : t ≤ s) :
    (∫ u in t..s, if X u = i then D (L i u) else 0) ≤ (w (L i t))⁻¹ := by
  have hf := continuousOn_weight_deriv_div_sq hw hC
  have hi (u) (hu : 0 ≤ u) := intervalIntegrable_occupation (ρ := ρ) (hG := hG)
    hw hc hχ htend i hu hf
  have hle (u) (hu : 0 ≤ u) : ℓ i ≤ L i u := (localTime_mem_Icc hw hc hχ i hu).1
  rw [← intervalIntegral.integral_interval_sub_left (hi s (ht.trans hs)) (hi t ht),
    integral_occupation hw hc hχ htend i (ht.trans hs) hf,
    integral_occupation hw hc hχ htend i ht hf,
    integral_weight_deriv_div_sq hw hC (hc i) (hle s (ht.trans hs)),
    integral_weight_deriv_div_sq hw hC (hc i) (hle t ht), sub_sub_sub_cancel_left]
  exact sub_le_self _ (inv_pos.mpr (hw _ ((hc i).trans (hle s (ht.trans hs))))).le

/-- After time t we bound the absolute drift at each vertex by the
derivative of its negative reciprocal weight times a fixed coefficient.
The coefficient can depend on t and on the sample path. -/
theorem eVariationOn_le_of_occupation [Fintype V] {t : ℝ} (ht : 0 ≤ t)
    {f : ℝ → ℝ} (hf : ∀ s, 0 ≤ s → IntervalIntegrable f volume 0 s)
    (B : V → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hbound : ∀ u, t ≤ u → |f u| ≤ B (X u) * D (L (X u) u)) :
    eVariationOn (fun s ↦ ∫ u in (0 : ℝ)..s, f u) (Ioi t) ≤
      ENNReal.ofReal (∑ i, B i * (w (L i t))⁻¹) := by
  refine eVariationOn_integral_le ht hf fun s hs ↦ ?_
  let g (i : V) (u : ℝ) := B i * (if X u = i then D (L i u) else 0)
  have hi (i : V) (_ : i ∈ Finset.univ) : IntervalIntegrable (g i) volume t s := by
    have hi' (u) (hu : 0 ≤ u) := intervalIntegrable_occupation (ρ := ρ) (hG := hG)
      hw hc hχ htend i hu (continuousOn_weight_deriv_div_sq hw hC)
    exact ((hi' t ht).symm.trans (hi' s (ht.trans hs))).const_mul _
  have hsum : IntervalIntegrable (fun u ↦ ∑ i, g i u) volume t s := by
    simpa only [← Finset.sum_apply] using! IntervalIntegrable.sum Finset.univ hi
  refine (intervalIntegral.integral_mono_on hs
    ((hf _ ht).symm.trans (hf _ (ht.trans hs))).abs hsum ?_).trans ?_
  · intro u hu
    simpa [g, mul_ite] using hbound u hu.1
  · rw [intervalIntegral.integral_finsetSum hi]
    refine sum_le_sum fun i _ ↦ ?_
    unfold g
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (integral_occupation_deriv_div_sq hw hC hc hχ htend i ht hs) (hB i)

end NonlinearVRJP
