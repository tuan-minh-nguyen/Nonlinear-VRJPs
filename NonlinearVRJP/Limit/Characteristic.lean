/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import NonlinearVRJP.Limit.Exponential
import NonlinearVRJP.Limit.Cancellation

/-!
# Characteristic functions of martingales with small increments

For the finite-dimensional convergence in `paper/main.tex`, lines 2286–2292,
we prove a scalar martingale limit under quantitative bounds available for the
walk. We estimate the change in the expectation of the compensated exponential
on short deterministic intervals. We may choose their length separately at
each scale.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝒢 : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}

private noncomputable def compensatedExp (x a : ℝ) : ℂ :=
  Complex.exp ((x : ℂ) * Complex.I + (a : ℂ) / 2)

private lemma norm_compensatedExp (x a : ℝ) :
    ‖compensatedExp x a‖ = Real.exp (a / 2) := by
  simp [compensatedExp, Complex.norm_exp]

private lemma adapted_bracket (hM : Martingale M 𝒢 P)
    (hA : Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) 𝒢 P) (t : ℝ≥0) :
    StronglyMeasurable[𝒢 t] (A t) := by
  have h := ((hM.stronglyAdapted t).pow 2).sub (hA.stronglyAdapted t)
  simpa only [Pi.sub_def, Pi.pow_apply, sub_sub_cancel] using h

private lemma adapted_compensatedExp (hM : Martingale M 𝒢 P)
    (hA : Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) 𝒢 P) (t : ℝ≥0) :
    StronglyMeasurable[𝒢 t] (fun ω ↦ compensatedExp (M t ω) (A t ω)) := by
  have hc : Continuous (fun p : ℝ × ℝ ↦ compensatedExp p.1 p.2) := by
    unfold compensatedExp
    fun_prop
  exact hc.comp_stronglyMeasurable ((hM.stronglyAdapted t).prodMk (adapted_bracket hM hA t))

private lemma norm_compensatedExp_increment {x y a b δ B : ℝ}
    (hx : |y - x| ≤ δ) (ha : |b - a| ≤ δ) (hd : δ ≤ 1 / 2)
    (hB : ‖compensatedExp x a‖ ≤ B) :
    ‖compensatedExp y b - compensatedExp x a -
       compensatedExp x a * (((y - x : ℝ) : ℂ) * Complex.I +
        (((b - a : ℝ) : ℂ) - ((y - x : ℝ) : ℂ) ^ 2) / 2)‖ ≤
    B * (100 * δ) * ((y - x) ^ 2 + |b - a|) := by
  have he : compensatedExp y b = compensatedExp x a * compensatedExp (y - x) (b - a) := by
    unfold compensatedExp
    rw [← Complex.exp_add, Complex.ofReal_sub, Complex.ofReal_sub]
    congr 1
    ring
  rw [he, sub_sub, ← mul_one_add, ← mul_sub, norm_mul, mul_assoc B]
  exact mul_le_mul hB (norm_exp_bracket_sub_le hx ha hd) (norm_nonneg _)
    ((norm_nonneg _).trans hB)

private lemma norm_sub_le_of_short {T : ℝ≥0} {f : ℝ≥0 → ℂ} {η L : ℝ} (hη : 0 < η)
    (h : ∀ s t : ℝ≥0, s ≤ t → t ≤ T → (t : ℝ) - s ≤ η →
      ‖f t - f s‖ ≤ L * ((t : ℝ) - s)) :
    ‖f T - f 0‖ ≤ L * T := by
  obtain ⟨m, hm⟩ := exists_lt_nsmul hη (T : ℝ)
  rw [nsmul_eq_mul] at hm
  suffices ∀ n : ℕ, ∀ t ≤ T, (t : ℝ) ≤ n * η → ‖f t - f 0‖ ≤ L * t from
    this m T le_rfl hm.le
  intro n
  induction n with
  | zero =>
    intro t _ ht
    have ht0 : t = 0 := NNReal.coe_eq_zero.mp (le_antisymm (by simpa using ht) t.2)
    simp [ht0]
  | succ n ih =>
    intro t ht htn
    let s : ℝ≥0 := ⟨min (t : ℝ) (n * η), le_min t.2 (by positivity)⟩
    have hst : s ≤ t := min_le_left (t : ℝ) _
    have hstep : (t : ℝ) - s ≤ η := by
      change (t : ℝ) - min (t : ℝ) (n * η) ≤ η
      rw [sub_le_comm, le_min_iff]
      rw [Nat.cast_succ] at htn
      constructor <;> linarith
    calc
      _ ≤ ‖f t - f s‖ + ‖f s - f 0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ L * ((t : ℝ) - s) + L * s :=
        add_le_add (h s t hst ht hstep) (ih s (hst.trans ht) (min_le_right _ _))
      _ = _ := by ring

variable [IsProbabilityMeasure P]

private lemma norm_integral_compensatedExp_sub {s t : ℝ≥0} {C D B δ : ℝ}
    (hM : Martingale M 𝒢 P) (hA : Martingale (fun u ω ↦ M u ω ^ 2 - A u ω) 𝒢 P)
    (hst : s ≤ t) (hMs : ∀ᵐ ω ∂P, |M s ω| ≤ C) (hMt : ∀ᵐ ω ∂P, |M t ω| ≤ C)
    (hFs : ∀ᵐ ω ∂P, ‖compensatedExp (M s ω) (A s ω)‖ ≤ B)
    (hFt : ∀ᵐ ω ∂P, ‖compensatedExp (M t ω) (A t ω)‖ ≤ B)
    (hB : 0 ≤ B) (hδ : 0 < δ) (hd : δ ≤ 1 / 2) (hD : D ≤ δ)
    (hx : ∀ᵐ ω ∂P, |M t ω - M s ω| ≤ δ) (ha : ∀ᵐ ω ∂P, |A t ω - A s ω| ≤ D) :
    ‖(∫ ω, compensatedExp (M t ω) (A t ω) ∂P) -
      ∫ ω, compensatedExp (M s ω) (A s ω) ∂P‖ ≤ B * (100 * δ) * (D + D) := by
  have hs := adapted_compensatedExp hM hA s
  have ht := adapted_compensatedExp hM hA t
  have hi := Integrable.of_bound ((hs.mono (𝒢.le _)).aestronglyMeasurable) B hFs
  have hj := Integrable.of_bound ((ht.mono (𝒢.le _)).aestronglyMeasurable) B hFt
  have hc := integrable_exp_correction hM hA hst hMs hs hFs
  have hz := integral_exp_correction_eq_zero hM hA hst hMs hs hFs
  have hsq : Integrable (fun ω ↦ (M t ω - M s ω) ^ 2) P := by
    refine Integrable.of_bound
      ((((hM.stronglyAdapted t).mono (𝒢.le _)).sub ((hM.stronglyAdapted s).mono (𝒢.le _))).pow 2).aestronglyMeasurable
      (δ ^ 2) ?_
    filter_upwards [hx] with ω h
    simp only [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  have ha' : Integrable (fun ω ↦ A t ω - A s ω) P := by
    refine Integrable.of_bound (((adapted_bracket hM hA t).mono (𝒢.le _)).sub
      ((adapted_bracket hM hA s).mono (𝒢.le _))).aestronglyMeasurable D ?_
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using ha
  have hmean : (∫ ω, (M t ω - M s ω) ^ 2 ∂P) ≤ D := by
    rw [integral_sq_sub_eq_integral_sub hM hA hst hMs hMt]
    simpa using integral_mono_ae ha' (integrable_const D)
      (ha.mono fun _ h ↦ (le_abs_self _).trans h)
  have hpos : 0 ≤ B * (100 * δ) := by positivity
  rw [← integral_sub hj hi, ← sub_zero (∫ ω, _ ∂P), ← hz, ← integral_sub
    (f := fun ω ↦ compensatedExp (M t ω) (A t ω) - compensatedExp (M s ω) (A s ω))
    (hj.sub hi) hc]
  have hint : Integrable (fun ω ↦ (M t ω - M s ω) ^ 2 + D) P := hsq.add (integrable_const D)
  refine (norm_integral_le_of_norm_le (hint.const_mul (B * (100 * δ))) ?_).trans ?_
  · filter_upwards [hx, ha, hFs] with ω hx' ha₁ hf
    exact (norm_compensatedExp_increment hx' (ha₁.trans hD) hd hf).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right ha₁ _) hpos)
  · rw [integral_const_mul, integral_add hsq (integrable_const _)]
    simpa using mul_le_mul_of_nonneg_left (add_le_add_left hmean D) hpos


private lemma norm_integral_compensatedExp_sub_one {T : ℝ≥0} {K r : ℝ}
    (hM : Martingale M 𝒢 P) (hA : Martingale (fun u ω ↦ M u ω ^ 2 - A u ω) 𝒢 P)
    (h₀ : ∀ᵐ ω ∂P, M 0 ω = 0 ∧ A 0 ω = 0) (hK : 0 < K) (hr : 0 < r)
    (hsmall : K / r + K / r ≤ 1 / 2)
    (hb : ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      |A t ω - A s ω| ≤ K * ((t : ℝ) - s) ∧
      |M t ω - M s ω| ≤ K / r + K * r * ((t : ℝ) - s)) :
    ‖(∫ ω, compensatedExp (M T ω) (A T ω) ∂P) - 1‖ ≤
      Real.exp (K * T / 2) * (100 * (K / r + K / r)) * (K + K) * T := by
  let f := fun t ↦ ∫ ω, compensatedExp (M t ω) (A t ω) ∂P
  have hf : f 0 = 1 := by
    have e : (fun ω ↦ compensatedExp (M 0 ω) (A 0 ω)) =ᵐ[P] fun _ ↦ (1 : ℂ) := by
      filter_upwards [h₀] with ω h
      simp [compensatedExp, h.1, h.2]
    unfold f
    rw [integral_congr_ae e]
    simp
  have hbound (t : ℝ≥0) (ht : t ≤ T) :
      ∀ᵐ ω ∂P, |M t ω| ≤ K / r + K * r * T ∧
        ‖compensatedExp (M t ω) (A t ω)‖ ≤ Real.exp (K * T / 2) := by
    filter_upwards [h₀, hb] with ω h h'
    obtain ⟨ha, hm⟩ := h' 0 t zero_le ht
    rw [h.1, sub_zero, NNReal.coe_zero, sub_zero] at hm
    rw [h.2, sub_zero, NNReal.coe_zero, sub_zero] at ha
    have ht' : (t : ℝ) ≤ T := ht
    rw [norm_compensatedExp]
    exact ⟨hm.trans (by gcongr), Real.exp_le_exp.mpr
      (by have := (le_abs_self _).trans ha; gcongr; exact this.trans (by gcongr))⟩
  change ‖f T - 1‖ ≤ _
  rw [← hf]
  apply norm_sub_le_of_short (η := K / r / (K + K * r)) (by positivity)
  intro s t hst ht hη
  have hu : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr hst
  have he := (le_div_iff₀ (show 0 < K + K * r by positivity)).mp hη
  have hD : K * ((t : ℝ) - s) ≤ K / r + K / r := by
    have := mul_nonneg (mul_pos hK hr).le hu
    have := div_pos hK hr
    linarith
  have hx : ∀ᵐ ω ∂P, |M t ω - M s ω| ≤ K / r + K / r := by
    filter_upwards [hb] with ω h
    refine (h s t hst ht).2.trans ?_
    have := mul_nonneg hK.le hu
    linarith
  have hs' := hbound s (hst.trans ht)
  have ht' := hbound t ht
  refine (norm_integral_compensatedExp_sub hM hA hst (hs'.mono fun _ h ↦ h.1)
    (ht'.mono fun _ h ↦ h.1) (hs'.mono fun _ h ↦ h.2) (ht'.mono fun _ h ↦ h.2)
    (by positivity) (by positivity) hsmall hD hx (hb.mono fun _ h ↦ (h s t hst ht).1)).trans ?_
  exact le_of_eq (by ring)

private lemma tendsto_integral_exp_bracket_error {A : ℕ → Ω → ℝ} {a B : ℝ}
    (hmeas : ∀ n, StronglyMeasurable (A n)) (hb : ∀ n, ∀ᵐ ω ∂P, A n ω ≤ B)
    (ha : TendstoInMeasure P A atTop (fun _ ↦ a)) :
    Tendsto (fun n ↦ ∫ ω, ‖Complex.exp ((A n ω : ℂ) / 2) - Complex.exp ((a : ℂ) / 2)‖ ∂P)
      atTop (𝓝 0) := by
  let d := fun x : ℝ ↦ ‖Complex.exp ((x : ℂ) / 2) - Complex.exp ((a : ℂ) / 2)‖
  have hd : Continuous d := by unfold d; fun_prop
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, -, hlim⟩ := (ha.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have he : (∫ _ : Ω, d a ∂P) = 0 := by simp [d]
  rw [← he]
  refine tendsto_integral_of_dominated_convergence
    (F := fun k ω ↦ d (A (ns (ms k)) ω)) (fun _ ↦ Real.exp (B / 2) + Real.exp (a / 2))
    (fun _ ↦ (hd.comp_stronglyMeasurable (hmeas _)).aestronglyMeasurable)
    (integrable_const _) (fun k ↦ ?_) (hlim.mono fun _ h ↦ (hd.tendsto _).comp h)
  filter_upwards [hb (ns (ms k))] with ω h
  unfold d
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine (norm_sub_le _ _).trans ?_
  simp only [Complex.norm_exp, Complex.div_ofNat_re, Complex.ofReal_re]
  gcongr

/-- We prove convergence of the characteristic function at unit frequency.
For a linear combination of martingales, we include the frequency in its
coefficients. We only require convergence in probability of the terminal
bracket. The bound on the increments of M allows jumps of order 1/r. -/
theorem tendsto_martingale_exp {T : ℝ≥0} {r : ℕ → ℝ} {K a : ℝ}
    {𝒢 : ℕ → Filtration ℝ≥0 mΩ} {M A : ℕ → ℝ≥0 → Ω → ℝ}
    (hM : ∀ n, Martingale (M n) (𝒢 n) P)
    (hA : ∀ n, Martingale (fun t ω ↦ M n t ω ^ 2 - A n t ω) (𝒢 n) P)
    (h₀ : ∀ n, ∀ᵐ ω ∂P, M n 0 ω = 0 ∧ A n 0 ω = 0)
    (hr : ∀ n, 0 < r n) (hr' : Tendsto r atTop atTop) (hK : 0 < K)
    (hb : ∀ n, ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      |A n t ω - A n s ω| ≤ K * ((t : ℝ) - s) ∧
      |M n t ω - M n s ω| ≤ K / r n + K * r n * ((t : ℝ) - s))
    (ha : TendstoInMeasure P (fun n ω ↦ A n T ω) atTop (fun _ ↦ a)) :
    Tendsto (fun n ↦ ∫ ω, Complex.exp ((M n T ω : ℂ) * Complex.I) ∂P)
      atTop (𝓝 (Complex.exp (-(a : ℂ) / 2))) := by
  have hdiv := (tendsto_const_nhds (x := K)).div_atTop hr'
  have hδ : Tendsto (fun n ↦ K / r n + K / r n) atTop (𝓝 0) := by
    simpa only [add_zero] using hdiv.add hdiv
  let F := fun n ω ↦ compensatedExp (M n T ω) (A n T ω)
  have hf : Tendsto (fun n ↦ ∫ ω, F n ω ∂P) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim := (((hδ.const_mul 100).const_mul (Real.exp (K * T / 2))).mul_const
      (K + K)).mul_const (T : ℝ)
    simp only [mul_zero, zero_mul] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hδ.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    exact norm_integral_compensatedExp_sub_one (hM n) (hA n) (h₀ n) hK (hr n) hn.le (hb n)
  have hbound (n : ℕ) : ∀ᵐ ω ∂P, A n T ω ≤ K * T := by
    filter_upwards [h₀ n, hb n] with ω h₀' h
    have h' := (h 0 T zero_le le_rfl).1
    rw [h₀'.2, sub_zero, NNReal.coe_zero, sub_zero] at h'
    exact (le_abs_self _).trans h'
  have he := tendsto_integral_exp_bracket_error
    (fun n ↦ (adapted_bracket (hM n) (hA n) T).mono ((𝒢 n).le _)) hbound ha
  let X := fun n ω ↦ Complex.exp ((M n T ω : ℂ) * Complex.I)
  let c := Complex.exp ((a : ℂ) / 2)
  have hd : Tendsto (fun n ↦ (∫ ω, F n ω ∂P) - (∫ ω, X n ω ∂P) * c) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    have hF : Integrable (F n) P := by
      refine Integrable.of_bound ((adapted_compensatedExp (hM n) (hA n) T).mono
        ((𝒢 n).le _)).aestronglyMeasurable (Real.exp (K * T / 2)) ?_
      filter_upwards [hbound n] with ω h
      rw [norm_compensatedExp]
      gcongr
    have hX : Integrable (X n) P := by
      have hx : Continuous (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I)) := by fun_prop
      exact Integrable.of_bound (hx.comp_stronglyMeasurable
        (((hM n).stronglyAdapted T).mono ((𝒢 n).le _))).aestronglyMeasurable 1
        (Eventually.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
    rw [sub_zero, ← integral_mul_const, ← integral_sub hF (hX.mul_const c)]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae ?_))
    filter_upwards with ω
    simp only [F, compensatedExp, Complex.exp_add, X, c, ← mul_sub, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have h := (hf.sub hd).mul_const (Complex.exp (-(a : ℂ) / 2))
  have hc : c * Complex.exp (-(a : ℂ) / 2) = 1 := by
    unfold c
    rw [← Complex.exp_add, neg_div, add_neg_cancel, Complex.exp_zero]
  simpa only [sub_sub_cancel, sub_zero, one_mul, mul_assoc, hc, mul_one] using h

end NonlinearVRJP
