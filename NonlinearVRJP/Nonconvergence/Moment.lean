/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second moment estimates for two stopped increments

For the zero-drift case of Proposition 4.1 (`paper/main.tex`, lines
612–658), we compare the increment X with the increment Y stopped at
an earlier time. We write D for the corresponding increment of the
predictable quadratic variation. On an event A in the observed past,
we compare X to a bounded random variable f measurable at the start.
-/

public section

open Set MeasureTheory Filter

namespace NonlinearVRJP

private lemma exists_moment_constants {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d > (0 : ℝ), ∃ K > (0 : ℝ), ∃ F > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ),
      c ≤ d * K ^ 2 ∧ 2 * (K + 1) ≤ d * F ∧
      2 * d * C + δ * (K + 1) + (2 * F * (K + 1) + c) * ε < c := by
  let d := c / (8 * C)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨K, hK⟩ := exists_gt (max 1 (c / d))
  obtain ⟨hK₁, hK₂⟩ := max_lt_iff.mp hK
  have hKp : 0 < K := zero_lt_one.trans hK₁
  let F := 2 * (K + 1) / d
  have hF : 0 < F := by unfold F; positivity
  let δ := c / (4 * (K + 1))
  let ε := c / (4 * (2 * F * (K + 1) + c))
  refine ⟨d, hd, K, hKp, F, hF, δ, by unfold δ; positivity, ε, by unfold ε; positivity,
    ?_, ?_, ?_⟩
  · rw [mul_comm d]
    exact ((div_lt_iff₀ hd).mp hK₂).le.trans
      (mul_le_mul_of_nonneg_right (by nlinarith : K ≤ K ^ 2) hd.le)
  · exact (mul_div_cancel₀ _ hd.ne').symm.le
  · have h₁ : d * (8 * C) = c := div_mul_cancel₀ _ (by positivity)
    have h₂ : δ * (4 * (K + 1)) = c := div_mul_cancel₀ _ (by positivity)
    have h₃ : ε * (4 * (2 * F * (K + 1) + c)) = c := div_mul_cancel₀ _ (by positivity)
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {c C K F a d δ : ℝ} {A G : Set Ω} {X Y D f : Ω → ℝ}

private lemma cross_term_bound {x y b : ℝ}
    (hd : 0 < d) (hK : 0 < K) (ha : 0 < a) (hδ : 0 < δ)
    (hKF : 2 * (K + 1) ≤ d * F) (hy : |y| ≤ (K + 1) * a) (hb : |b| ≤ F * a)
    (h : |x| ≤ F * a → |x - b| ≤ δ * a) :
    x * y ≤ b * y + d * x ^ 2 + δ * (K + 1) * a ^ 2 := by
  have hxy : x * y - b * y ≤ |x - b| * ((K + 1) * a) := by
    rw [← sub_mul]
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left hy (abs_nonneg _)))
  by_cases hx : |x| ≤ F * a
  · have h' := hxy.trans (mul_le_mul_of_nonneg_right (h hx) (by positivity))
    linarith only [h', show 0 ≤ d * x ^ 2 by positivity]
  · have h' : |x - b| ≤ 2 * |x| :=
      (abs_sub x b).trans (by linarith [le_of_not_ge hx])
    have h'' : 2 * (K + 1) * a ≤ d * |x| := by
      refine (mul_le_mul_of_nonneg_right hKF ha.le).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (not_le.mp hx).le hd.le
    calc
      x * y ≤ b * y + 2 * |x| * ((K + 1) * a) := by
        linarith only [hxy.trans (mul_le_mul_of_nonneg_right h' (by positivity))]
      _ = b * y + |x| * (2 * (K + 1) * a) := by ring
      _ ≤ b * y + |x| * (d * |x|) :=
        add_le_add_right (mul_le_mul_of_nonneg_left h'' (abs_nonneg _)) _
      _ = b * y + d * x ^ 2 := by rw [← mul_assoc, mul_comm |x| d, mul_assoc d, ← sq, sq_abs]
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

private lemma integral_cross_term_le
    (hd : 0 < d) (hK : 0 < K) (hF : 0 < F) (hδ : 0 < δ)
    (hKF : 2 * (K + 1) ≤ d * F) (ha : 0 < a) (hG : MeasurableSet G)
    (hX : IntegrableOn (fun ω ↦ X ω ^ 2) A P) (hY : IntegrableOn Y A P)
    (hy : ∀ᵐ ω ∂P.restrict A, |Y ω| ≤ (K + 1) * a)
    (hf : ∀ᵐ ω ∂P.restrict A, |f ω| ≤ F * a)
    (hgood : ∀ᵐ ω ∂P.restrict A, ω ∈ G → |X ω| ≤ F * a → |X ω - f ω| ≤ δ * a)
    (hm : Measurable f) (hz : (∫ ω in A, f ω * Y ω ∂P) = 0) :
    (∫ ω in A, X ω * Y ω ∂P) ≤ d * (∫ ω in A, X ω ^ 2 ∂P) +
      P.real A * (δ * (K + 1) * a ^ 2) + P.real (A \ G) * (2 * F * (K + 1) * a ^ 2) := by
  by_cases hi : Integrable (fun ω ↦ X ω * Y ω) (P.restrict A)
  · have hfY : Integrable (fun ω ↦ f ω * Y ω) (P.restrict A) :=
      Integrable.bdd_mul (c := F * a) hY hm.aestronglyMeasurable
        (hf.mono fun _ h ↦ by rw [Real.norm_eq_abs]; exact h)
    have hdX : Integrable (fun ω ↦ d * X ω ^ 2) (P.restrict A) :=
      Integrable.const_mul hX _
    let u := δ * (K + 1) * a ^ 2
    let v := 2 * F * (K + 1) * a ^ 2
    have hu := integrable_const (μ := P.restrict A) u
    have hv := (integrable_const (μ := P.restrict A) v).indicator hG.compl
    calc
      _ ≤ ∫ ω in A, f ω * Y ω + d * X ω ^ 2 + u + Gᶜ.indicator (fun _ ↦ v) ω ∂P := by
        refine integral_mono_ae hi (((hfY.fun_add hdX).fun_add hu).add hv) ?_
        filter_upwards [hy, hf, hgood] with ω hy' hf' hgood'
        by_cases hω : ω ∈ G
        · rw [indicator_of_notMem (notMem_compl_iff.mpr hω), add_zero]
          exact cross_term_bound hd hK ha hδ hKF hy' hf' (hgood' hω)
        · rw [indicator_of_mem (show ω ∈ Gᶜ from hω)]
          have hb (hx : |X ω| ≤ F * a) : |X ω - f ω| ≤ 2 * F * a :=
            (abs_sub _ _).trans (by linarith only [hf', hx])
          have he := cross_term_bound hd hK ha (by positivity : 0 < 2 * F) hKF hy' hf' hb
          exact he.trans (add_le_add_left (le_add_of_nonneg_right
            (by unfold u; positivity : 0 ≤ u)) _)
      _ = _ := by
        rw [integral_add ((hfY.fun_add hdX).fun_add hu) hv, integral_add (hfY.fun_add hdX) hu,
          integral_add hfY hdX, hz, zero_add, integral_const_mul, setIntegral_const,
          setIntegral_indicator hG.compl, setIntegral_const, smul_eq_mul, smul_eq_mul,
          ← Set.sdiff_eq]
  · rw [integral_undef hi]
    have hnn : 0 ≤ ∫ ω in A, X ω ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    positivity

private lemma integral_variation_lower
    (hd : 0 < d) (hKa : 0 ≤ K * a) (hK : c ≤ d * K ^ 2)
    (hG : MeasurableSet G)
    (hY : IntegrableOn (fun ω ↦ Y ω ^ 2) A P) (hD : IntegrableOn D A P)
    (hD₀ : ∀ᵐ ω ∂P.restrict A, 0 ≤ D ω)
    (hgood : ∀ᵐ ω ∂P.restrict A, ω ∈ G → |Y ω| < K * a → c * a ^ 2 ≤ D ω) :
    P.real A * (c * a ^ 2) ≤ (∫ ω in A, D ω ∂P) + d * (∫ ω in A, Y ω ^ 2 ∂P) +
      P.real (A \ G) * (c * a ^ 2) := by
  have hdY : Integrable (fun ω ↦ d * Y ω ^ 2) (P.restrict A) := Integrable.const_mul hY _
  have hD' : Integrable D (P.restrict A) := hD
  have hi := (integrable_const (μ := P.restrict A) (c * a ^ 2)).indicator hG.compl
  calc
    _ = ∫ _ω in A, c * a ^ 2 ∂P := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ ω in A, D ω + d * Y ω ^ 2 + Gᶜ.indicator (fun _ ↦ c * a ^ 2) ω ∂P := by
      refine integral_mono_ae (integrable_const _) ((hD'.fun_add hdY).add hi) ?_
      filter_upwards [hD₀, hgood] with ω hDω hω
      by_cases hg : ω ∈ G
      · rw [indicator_of_notMem (notMem_compl_iff.mpr hg), add_zero]
        rcases lt_or_ge |Y ω| (K * a) with h | h
        · exact (hω hg h).trans (le_add_of_nonneg_right (by positivity))
        · apply le_add_of_nonneg_of_le hDω
          refine (mul_le_mul_of_nonneg_right hK (sq_nonneg a)).trans ?_
          rw [mul_assoc, ← mul_pow]
          exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hKa h 2).trans
              (sq_abs _).le) hd.le
      · rw [indicator_of_mem (show ω ∈ Gᶜ from hg)]
        exact le_add_of_nonneg_left (by positivity)
    _ = _ := by
      rw [integral_add (hD'.fun_add hdY) hi, integral_add hD' hdY, integral_const_mul,
        setIntegral_indicator hG.compl, setIntegral_const, smul_eq_mul, ← Set.sdiff_eq]

/-- Under the two second moment bounds and the covariance identities,
the earlier increment Y cannot have a positive lower bound on its
quadratic variation on most of A if X is close to its predictor f.
We allow arbitrary behaviour off G and truncate the predictor at F a. -/
theorem exists_moment_contradiction (hc : 0 < c) (hC : 0 < C) :
    ∃ K > (0 : ℝ), ∃ F > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ),
      ∀ {a : ℝ} {A G : Set Ω} {X Y D f : Ω → ℝ},
      0 < a → 0 < P.real A → MeasurableSet G → P.real (A \ G) ≤ ε * P.real A →
      IntegrableOn (fun ω ↦ X ω ^ 2) A P → IntegrableOn (fun ω ↦ Y ω ^ 2) A P →
      IntegrableOn D A P → IntegrableOn Y A P →
      (∫ ω in A, X ω ^ 2 ∂P) ≤ C * a ^ 2 * P.real A →
      (∫ ω in A, Y ω ^ 2 ∂P) ≤ C * a ^ 2 * P.real A →
      (∀ᵐ ω ∂P.restrict A, |Y ω| ≤ (K + 1) * a) →
      (∀ᵐ ω ∂P.restrict A, |f ω| ≤ F * a) →
      (∀ᵐ ω ∂P.restrict A, 0 ≤ D ω) →
      (∀ᵐ ω ∂P.restrict A, ω ∈ G → |Y ω| < K * a → c * a ^ 2 ≤ D ω) →
      (∀ᵐ ω ∂P.restrict A, ω ∈ G → |X ω| ≤ F * a → |X ω - f ω| ≤ δ * a) →
      Measurable f →
      (∫ ω in A, X ω * Y ω ∂P) = (∫ ω in A, D ω ∂P) →
      (∫ ω in A, f ω * Y ω ∂P) = 0 → False := by
  obtain ⟨d, hd, K, hK, F, hF, δ, hδ, ε, hε, hK', hF', he⟩ := exists_moment_constants hc hC
  refine ⟨K, hK, F, hF, δ, hδ, ε, hε, ?_⟩
  intro a A G X Y D f ha hA hG hbad hX hY hD hYi hXb hYb hy hf hD₀ hgood hclose hm hcov hz
  have hupper := integral_cross_term_le hd hK hF hδ hF' ha hG hX hYi hy hf hclose hm hz
  rw [hcov] at hupper
  have hlower := integral_variation_lower hd (mul_pos hK ha).le hK' hG hY hD hD₀ hgood
  have hu := mul_le_mul_of_nonneg_left hXb hd.le
  have hv := mul_le_mul_of_nonneg_left hYb hd.le
  have hw := mul_le_mul_of_nonneg_left hbad
    (by positivity : 0 ≤ (2 * F * (K + 1) + c) * a ^ 2)
  have hh := mul_lt_mul_of_pos_right he (mul_pos (sq_pos_of_pos ha) hA)
  linarith only [hupper, hlower, hu, hv, hw, hh]

end NonlinearVRJP
