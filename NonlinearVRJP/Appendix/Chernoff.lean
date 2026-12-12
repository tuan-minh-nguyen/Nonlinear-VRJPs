/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Process.Stopping
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional Chernoff inequalities between two stopping times

We prove Lemma B.7 of `paper/main.tex`, lines 2541–2586. We include the increment
at time n + 1 exactly on the event K ≤ n < L. For each event B measurable
at K, we bound the integral of the exponential over B at every deterministic
time. We then let the deterministic time tend to infinity.
-/

public section

open Set MeasureTheory Filter Topology

namespace NonlinearVRJP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝒢 : Filtration ℕ mΩ} {K L : Ω → ℕ}

/-- By convexity, we bound the exponential by an affine function of z − p. -/
private theorem chernoff_exp_le {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (θ p : ℝ) :
    Real.exp (θ * z - (Real.exp θ - 1) * p) ≤
      1 + (z - p) * ((Real.exp θ - 1) * Real.exp (-((Real.exp θ - 1) * p))) := by
  let c := Real.exp θ - 1
  have h := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ θ)
    (sub_nonneg.mpr hz.2) hz.1 (sub_add_cancel 1 z)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero] at h
  have h' : Real.exp (θ * z) ≤ Real.exp (c * p) + (z - p) * c := by
    rw [mul_comm θ]
    dsimp [c]
    linarith [Real.add_one_le_exp ((Real.exp θ - 1) * p)]
  rw [sub_eq_add_neg (θ * z), Real.exp_add]
  refine (mul_le_mul_of_nonneg_right h' (Real.exp_nonneg _)).trans_eq ?_
  rw [add_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_assoc]

/-- We integrate the affine bound over B. Only the intersection of B with the
event D on which we take the increment needs to be measurable at this time. -/
private theorem chernoff_step {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {B D : Set Ω}
    (hD : MeasurableSet[m] D) (hBD : MeasurableSet[m] (B ∩ D))
    {Z Y : Ω → ℝ} (hZ : Measurable[m] Z) (hZi : Integrable Z P)
    (hZp : ∀ ω, 0 ≤ Z ω) (hY : Measurable[mΩ] Y) (hYb : ∀ᵐ ω ∂P, Y ω ∈ Icc (0 : ℝ) 1)
    (θ : ℝ) :
    let W := fun ω ↦ Z ω * Real.exp
      (D.indicator (fun w ↦ θ * Y w - (Real.exp θ - 1) * P[Y | m] w) ω)
    Integrable W P ∧ (∫ ω in B, W ω ∂P) ≤ ∫ ω in B, Z ω ∂P := by
  intro W
  let p := P[Y | m]
  let c := Real.exp θ - 1
  let g := fun ω ↦ c * Real.exp (-(c * p ω)) * Z ω
  have hDm : MeasurableSet[mΩ] D := hm _ hD
  have hp : Measurable[m] p := stronglyMeasurable_condExp.measurable
  have hYi : Integrable Y P := by
    refine Integrable.of_bound hY.aestronglyMeasurable 1 ?_
    filter_upwards [hYb] with ω h
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have hpb : ∀ᵐ ω ∂P, p ω ∈ Icc (0 : ℝ) 1 := by
    have hlo : 0 ≤ᵐ[P] p := condExp_nonneg (hYb.mono fun _ h ↦ h.1)
    have hhi : p ≤ᵐ[P] P[fun _ ↦ (1 : ℝ) | m] :=
      condExp_mono hYi (integrable_const _) (hYb.mono fun _ h ↦ h.2)
    rw [condExp_const hm] at hhi
    filter_upwards [hlo, hhi] with ω hl hh using ⟨hl, hh⟩
  have hg : Measurable[m] g := (((hp.const_mul c).neg.exp.const_mul c).mul hZ)
  have hgi : Integrable g P := by
    refine hZi.bdd_mul ((((hp.const_mul c).neg.exp.const_mul c).mono hm le_rfl).aestronglyMeasurable)
      (c := |c| * Real.exp |c|) ?_
    filter_upwards [hpb] with ω h
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_of_nonneg h.1]
    exact mul_le_of_le_one_right (abs_nonneg _) h.2
  have hpi : Integrable p P := integrable_condExp
  have hi : Integrable ((Y - p) * g) P := by
    refine hgi.bdd_mul (hYi.sub hpi).aestronglyMeasurable (c := 1) ?_
    filter_upwards [hYb, hpb] with ω hy h
    rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
    constructor <;> linarith [hy.1, hy.2, h.1, h.2]
  have he : P[(Y - p) * g | m] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_right hg.stronglyMeasurable hi (hYi.sub hpi),
      condExp_sub hYi hpi m] with ω h₁ h₂
    rw [h₁, Pi.mul_apply, h₂, Pi.sub_apply,
      condExp_of_stronglyMeasurable hm hp.stronglyMeasurable hpi]
    exact (congrArg (· * g ω) (sub_self (p ω))).trans (zero_mul _)
  have hz : (∫ ω in B, D.indicator ((Y - p) * g) ω ∂P) = 0 := by
    rw [setIntegral_indicator hDm, ← setIntegral_condExp hm hi hBD]
    exact (integral_congr_ae (ae_restrict_of_ae he)).trans (integral_zero _ _)
  have hle : W ≤ᵐ[P] Z + D.indicator ((Y - p) * g) := by
    filter_upwards [hYb] with ω h
    by_cases hw : ω ∈ D
    · simp only [W, Pi.add_apply, indicator_of_mem hw, Pi.mul_apply, Pi.sub_apply]
      refine (mul_le_mul_of_nonneg_left (chernoff_exp_le h θ (p ω)) (hZp ω)).trans_eq ?_
      dsimp [g, c]
      ring
    · simp [W, hw]
  have hWi : Integrable W P := by
    have hW : Measurable[mΩ] W := (hZ.mono hm le_rfl).mul
      (((hY.const_mul θ).sub ((hp.mono hm le_rfl).const_mul c)).indicator hDm).exp
    refine (hZi.add (hi.indicator hDm)).mono' hW.aestronglyMeasurable ?_
    filter_upwards [hle] with ω hw
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ W ω from
      mul_nonneg (hZp ω) (Real.exp_nonneg _))]
    exact hw
  refine ⟨hWi, (setIntegral_mono_ae hWi.integrableOn
    (hZi.add (hi.indicator hDm)).integrableOn hle).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hZi.integrableOn (hi.indicator hDm).integrableOn, hz, add_zero]

private def betweenTimes (K L : Ω → ℕ) (n : ℕ) : Set Ω :=
  {ω | (K ω : WithTop ℕ) ≤ ↑n} ∩ {ω | (n : WithTop ℕ) < ↑(L ω)}

variable (hK : IsStoppingTime 𝒢 (fun ω ↦ (K ω : WithTop ℕ)))
  (hL : IsStoppingTime 𝒢 (fun ω ↦ (L ω : WithTop ℕ)))

include hK hL in
private theorem measurableSet_betweenTimes (n : ℕ) :
    MeasurableSet[𝒢 n] (betweenTimes K L n) := by
  exact (hK n).inter (hL.measurableSet_gt n)

omit mΩ in
private theorem sum_betweenTimes (Y : ℕ → Ω → ℝ) (ω : Ω) {n : ℕ} (hn : L ω ≤ n) :
    ∑ i ∈ Finset.range n, (betweenTimes K L i).indicator (Y i) ω =
      ∑ i ∈ Finset.Ico (K ω) (L ω), Y i ω := by
  classical
  have h : (Finset.range n).filter (fun i ↦ ω ∈ betweenTimes K L i) =
      Finset.Ico (K ω) (L ω) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨_, h₁, h₂⟩
      exact ⟨WithTop.coe_le_coe.mp h₁, WithTop.coe_lt_coe.mp h₂⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨lt_of_lt_of_le h₂ hn, WithTop.coe_le_coe.mpr h₁, WithTop.coe_lt_coe.mpr h₂⟩
  simp only [indicator_apply, ← Finset.sum_filter, h]

include hK hL in
private theorem measurable_sum_betweenTimes {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) :
    Measurable (fun ω ↦ ∑ i ∈ Finset.Ico (K ω) (L ω), Y i ω) := by
  let U := fun n ω ↦ ∑ i ∈ Finset.range n, (betweenTimes K L i).indicator (Y i) ω
  refine measurable_of_tendsto_metrizable' (f := U) atTop ?_ (tendsto_pi_nhds.mpr ?_)
  · intro n
    exact Finset.measurable_sum _ fun i _ ↦
      (hY i).indicator (𝒢.le i _ (measurableSet_betweenTimes hK hL i))
  · intro ω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (L ω)] with n hn
    exact (sum_betweenTimes Y ω hn).symm

variable {ξ : ℕ → Ω → ℝ}

include hK hL in
private theorem chernoff_integral (ha : ∀ n, Measurable[𝒢 (n + 1)] (ξ (n + 1)))
    (hb : ∀ n, ∀ᵐ ω ∂P, ξ (n + 1) ω ∈ Icc (0 : ℝ) 1)
    (θ : ℝ) {B : Set Ω} (hB : MeasurableSet[hK.measurableSpace] B) (n : ℕ) :
    let Y := fun i ω ↦ θ * ξ (i + 1) ω - (Real.exp θ - 1) * P[ξ (i + 1) | 𝒢 i] ω
    let Z := fun ω ↦ Real.exp (∑ i ∈ Finset.range n, (betweenTimes K L i).indicator (Y i) ω)
    Integrable Z P ∧ (∫ ω in B, Z ω ∂P) ≤ P.real B := by
  intro Y
  let Z := fun n ω ↦ Real.exp (∑ i ∈ Finset.range n, (betweenTimes K L i).indicator (Y i) ω)
  change Integrable (Z n) P ∧ (∫ ω in B, Z n ω ∂P) ≤ P.real B
  induction n with
  | zero =>
    simp only [Z, Finset.range_zero, Finset.sum_empty, Real.exp_zero, setIntegral_const,
      smul_eq_mul, mul_one]
    exact ⟨integrable_const _, le_rfl⟩
  | succ n ih =>
    have hD := measurableSet_betweenTimes hK hL n
    have hBD : MeasurableSet[𝒢 n] (B ∩ betweenTimes K L n) := by
      have h := ((hK.measurableSet B).mp hB).2 n
      rw [betweenTimes, ← Set.inter_assoc]
      exact h.inter (hL.measurableSet_gt n)
    have hZn : Measurable[𝒢 n] (Z n) := by
      apply Measurable.exp
      apply Finset.measurable_sum
      intro i hi
      have hin : i + 1 ≤ n := Finset.mem_range.mp hi
      have hp : Measurable[𝒢 i] (P[ξ (i + 1) | 𝒢 i]) := stronglyMeasurable_condExp.measurable
      exact ((((ha i).mono (𝒢.mono hin) le_rfl).const_mul θ).sub
        ((hp.mono (𝒢.mono (Nat.le_of_succ_le hin)) le_rfl).const_mul _)).indicator
          (𝒢.mono (Nat.le_of_succ_le hin) _ (measurableSet_betweenTimes hK hL i))
    have h := chernoff_step (𝒢.le n) hD hBD hZn ih.1 (fun ω ↦ Real.exp_nonneg _)
      ((ha n).mono (𝒢.le _) le_rfl) (hb n) θ
    have he : Z (n + 1) = fun ω ↦ Z n ω * Real.exp
        ((betweenTimes K L n).indicator (Y n) ω) := by
      funext ω
      simp only [Z, Finset.sum_range_succ, Real.exp_add]
    rw [he]
    exact ⟨h.1, h.2.trans ih.2⟩

include hK hL in
private theorem chernoff_condExp_le (ha : ∀ n, Measurable[𝒢 (n + 1)] (ξ (n + 1)))
    (hb : ∀ n, ∀ᵐ ω ∂P, ξ (n + 1) ω ∈ Icc (0 : ℝ) 1)
    (θ b : ℝ) {A : Set Ω} (hA : MeasurableSet A)
    (h : ∀ ω ∈ A, b ≤ θ * (∑ i ∈ Finset.Ico (K ω) (L ω), ξ (i + 1) ω) -
      (Real.exp θ - 1) * (∑ i ∈ Finset.Ico (K ω) (L ω), P[ξ (i + 1) | 𝒢 i] ω)) :
    ∀ᵐ ω ∂P, (P[A.indicator (fun _ ↦ (1 : ℝ)) | hK.measurableSpace]) ω ≤ Real.exp (-b) := by
  have hm := hK.measurableSpace_le
  have hI : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) P := (integrable_const _).indicator hA
  refine ae_of_ae_trim hm ?_
  refine ae_le_of_forall_setIntegral_le (integrable_condExp.trim hm stronglyMeasurable_condExp)
    (integrable_const _) ?_
  intro B hB _
  let S := fun n : ℕ ↦ (B ∩ A) ∩ {ω | (L ω : WithTop ℕ) ≤ ↑n}
  have hs : ∀ n, MeasurableSet (S n) := fun n ↦
    ((hm _ hB).inter hA).inter (𝒢.le n _ (hL n))
  have hmono : Monotone S := fun _ _ hij _ hω ↦
    ⟨hω.1, le_trans hω.2 (WithTop.coe_le_coe.mpr hij)⟩
  have hU : (⋃ n, S n) = B ∩ A := by
    ext ω
    exact mem_iUnion.trans ⟨fun ⟨_, hω⟩ ↦ hω.1,
      fun hω ↦ ⟨L ω, hω, show (L ω : WithTop ℕ) ≤ ↑(L ω) from le_rfl⟩⟩
  have hlim := tendsto_setIntegral_of_monotone hs hmono
    (integrable_const (μ := P) (Real.exp b)).integrableOn
  rw [hU] at hlim
  have htest : (∫ _ in B ∩ A, Real.exp b ∂P) ≤ P.real B := by
    refine le_of_tendsto hlim (Eventually.of_forall ?_)
    intro n
    let Y := fun i ω ↦ θ * ξ (i + 1) ω - (Real.exp θ - 1) * P[ξ (i + 1) | 𝒢 i] ω
    let Z := fun ω ↦ Real.exp (∑ i ∈ Finset.range n, (betweenTimes K L i).indicator (Y i) ω)
    obtain ⟨hi, hb'⟩ := chernoff_integral hK hL ha hb θ hB n
    calc
      (∫ _ in S n, Real.exp b ∂P) ≤ ∫ ω in S n, Z ω ∂P := by
        refine setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn (hs n) ?_
        intro ω hω
        apply Real.exp_le_exp.mpr
        have hl : L ω ≤ n := WithTop.coe_le_coe.mp hω.2
        rw [sum_betweenTimes (K := K) (L := L) Y ω hl]
        simpa only [Y, Finset.mul_sum, ← Finset.sum_sub_distrib] using h ω hω.1.2
      _ ≤ ∫ ω in B, Z ω ∂P :=
        setIntegral_mono_set hi.integrableOn (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
          (ae_of_all _ fun _ hω ↦ hω.1.1)
      _ ≤ P.real B := hb'
  rw [← setIntegral_trim hm stronglyMeasurable_condExp hB,
    ← setIntegral_trim hm stronglyMeasurable_const hB, setIntegral_condExp hm hI hB,
    setIntegral_indicator hA, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    mul_one, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  rwa [setIntegral_const, smul_eq_mul] at htest

omit mΩ in
private theorem sum_Ioc_eq_sum_succ (Y : ℕ → ℝ) (k l : ℕ) :
    ∑ i ∈ Finset.Ioc k l, Y i = ∑ i ∈ Finset.Ico k l, Y (i + 1) := by
  rw [← Finset.Ico_add_one_add_one_eq_Ioc, ← Finset.sum_Ico_add]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg Y (add_comm 1 i)

include hK hL in
/-- Lemma B.7 of `paper/main.tex`, lines 2541–2586. We write X for the sum of
the observations ξ and S for the sum of their conditional means p over (K, L].
We express both conditional probabilities as conditional expectations of
indicators given the σ-algebra at K. Both times take values in ℕ and need
no deterministic upper bound. When L < K both sums are empty. -/
theorem conditional_chernoff (ha : ∀ n, Measurable[𝒢 (n + 1)] (ξ (n + 1)))
    (hb : ∀ n, ∀ᵐ ω ∂P, ξ (n + 1) ω ∈ Icc (0 : ℝ) 1)
    {x : ℝ} (hx : 0 < x) :
    let c := min ((1 - Real.log 2) / 2) (2 * Real.log 2 - 1)
    let p := fun n ↦ P[ξ n | 𝒢 (n - 1)]
    let X := fun ω ↦ ∑ n ∈ Finset.Ioc (K ω) (L ω), ξ n ω
    let S := fun ω ↦ ∑ n ∈ Finset.Ioc (K ω) (L ω), p n ω
    let A := {ω | X ω ≤ S ω / 2 ∧ x ≤ S ω}
    let B := {ω | 2 * x ≤ X ω ∧ S ω ≤ x}
    0 < c ∧
      (∀ᵐ ω ∂P, P[A.indicator (fun _ ↦ (1 : ℝ)) | hK.measurableSpace] ω ≤ Real.exp (-c * x)) ∧
      (∀ᵐ ω ∂P, P[B.indicator (fun _ ↦ (1 : ℝ)) | hK.measurableSpace] ω ≤ Real.exp (-c * x)) := by
  intro c p X S A B
  have hX : X = fun ω ↦ ∑ i ∈ Finset.Ico (K ω) (L ω), ξ (i + 1) ω :=
    funext fun ω ↦ sum_Ioc_eq_sum_succ (fun i ↦ ξ i ω) _ _
  have hS : S = fun ω ↦ ∑ i ∈ Finset.Ico (K ω) (L ω), P[ξ (i + 1) | 𝒢 i] ω :=
    funext fun ω ↦ sum_Ioc_eq_sum_succ (fun i ↦ p i ω) _ _
  have hXm : Measurable X := by
    rw [hX]
    exact measurable_sum_betweenTimes hK hL (Y := fun i ↦ ξ (i + 1))
      (fun i ↦ (ha i).mono (𝒢.le _) le_rfl)
  have hSm : Measurable S := by
    rw [hS]
    exact measurable_sum_betweenTimes hK hL (Y := fun i ↦ P[ξ (i + 1) | 𝒢 i])
      (fun i ↦ (stronglyMeasurable_condExp.mono (𝒢.le i)).measurable)
  have hA : MeasurableSet A := (measurableSet_le hXm (hSm.div_const 2)).inter
    (measurableSet_le measurable_const hSm)
  have hB : MeasurableSet B := (measurableSet_le measurable_const hXm).inter
    (measurableSet_le hSm measurable_const)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₁ : 0 < (1 - Real.log 2) / 2 := by
    linarith [Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)]
  have h₂ : 0 < 2 * Real.log 2 - 1 := by
    have ht := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num) (by norm_num)
    rw [Real.log_inv] at ht
    linarith
  refine ⟨lt_min h₁ h₂, ?_, ?_⟩
  · rw [neg_mul]
    refine chernoff_condExp_le hK hL ha hb (-Real.log 2) (c * x) hA ?_
    intro ω hω
    change X ω ≤ S ω / 2 ∧ x ≤ S ω at hω
    rw [← congrFun hX ω, ← congrFun hS ω, Real.exp_neg,
      Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
    have hc : c ≤ (1 - Real.log 2) / 2 := min_le_left _ _
    refine (mul_le_mul_of_nonneg_right hc hx.le).trans ?_
    refine (mul_le_mul_of_nonneg_left hω.2 h₁.le).trans ?_
    linarith [mul_le_mul_of_nonneg_left hω.1 hlog.le]
  · rw [neg_mul]
    refine chernoff_condExp_le hK hL ha hb (Real.log 2) (c * x) hB ?_
    intro ω hω
    change 2 * x ≤ X ω ∧ S ω ≤ x at hω
    rw [← congrFun hX ω, ← congrFun hS ω, Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
    have hc : c ≤ 2 * Real.log 2 - 1 := min_le_right _ _
    refine (mul_le_mul_of_nonneg_right hc hx.le).trans ?_
    linarith [mul_le_mul_of_nonneg_left hω.1 hlog.le, hω.2]

end NonlinearVRJP
