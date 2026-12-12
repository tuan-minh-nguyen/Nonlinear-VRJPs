/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.Polarization
public import NonlinearVRJP.Analysis.BracketRescaling
public import NonlinearVRJP.Analysis.BracketLimit
public import NonlinearVRJP.Analysis.PowerApproximation
import NonlinearVRJP.Analysis.FluctuationIncrements
import NonlinearVRJP.Analysis.PairDifference
import NonlinearVRJP.Poisson.PairConditions
import NonlinearVRJP.Analysis.ScaledCadlag

/-!
# Predictable quadratic covariation of the rescaled martingales

In Theorem 1.3 (`paper/main.tex`, lines 2251–2286) we work with the
normalised martingales at rescaled time. For every pair we identify
a predictable covariation, expressed as a difference of continuous
nondecreasing functions. The formula holds simultaneously for every
time outside one null set.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

open scoped MeasureTheory.Filtration

variable {V Ω : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
  {G : SimpleGraph V} [G.LocallyFinite] [DecidableRel G.Adj]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
  {α : ℝ} {ϑ : V → ℝ}

/-- We use a common filtration for the martingales at all vertices.
Here D converts the martingale in the original time to the normalisation
of line 2264. The positive lower bound c can be chosen separately at
each scale. -/
theorem exists_fluctuation_bracket (hconn : G.Connected) (hϑ : ∀ v, 0 < ϑ v)
    (hα : 1 < α) (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
    (hind : iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)
    {n c : ℝ} (hn : 0 < n) (hc : 0 < c) (hmin : ∀ i, c ≤ n * ϑ i) :
    let g := neighborSet_nonempty_of_connected hconn
    let w := fun u : ℝ ↦ u ^ α
    let ℓ := fun v ↦ n * ϑ v
    let Y := fun ω e k ↦ χ e k ω
    let X := fun ω ↦ position g w ℓ ρ (Y ω)
    let L := fun ω ↦ localTime g w ℓ ρ (Y ω)
    let D := n ^ ((α + 1) / 2) * n ^ (α - 1)
    let M := fun i (t : ℝ≥0) ω ↦ D * compensatedPhi g c w ℓ ρ (Y ω) i ρ (n * t)
    ∃ 𝒢 : Filtration ℝ≥0 mΩ, (∀ i, Martingale (M i) 𝒢 P ∧
      (∀ t, MemLp (M i t) 2 P) ∧
      ∀ᵐ ω ∂P, M i 0 ω = 0 ∧ IsCadlag (fun t ↦ M i t ω)) ∧
      ∀ i j, ∃ H : ℝ≥0 → Ω → ℝ, IsStronglyPredictable 𝒢 H ∧
        (∀ ω, ∃ a b : ℝ≥0 → ℝ, a 0 = 0 ∧ b 0 = 0 ∧ Continuous a ∧ Continuous b ∧
          Monotone a ∧ Monotone b ∧ ∀ t, H t ω = a t - b t) ∧
        Martingale (fun t ω ↦ M i t ω * M j t ω - H t ω) 𝒢 P ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, H t ω = ∫ s in (0 : ℝ)..(t : ℝ),
          mixedBracket G α i j ρ (X ω (n * s)) (fun v ↦ L ω v (n * s) / n) := by
  intro g w ℓ Y X L D M
  let : MeasurableSpace V := ⊤
  let : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  have hw (s : ℝ) (hs : c ≤ s) : 0 < w s := Real.rpow_pos_of_pos (hc.trans_le hs) _
  have hm : MonotoneOn w (Ici c) :=
    fun _ hu _ _ huv ↦ Real.rpow_le_rpow (hc.le.trans hu) huv (zero_le_one.trans hα.le)
  have hdiff : ContDiffOn ℝ 1 w (Ici c) :=
    contDiffOn_id.rpow_const_of_ne (fun _ hu ↦ (hc.trans_le hu).ne')
  let ℱ := (positionFiltration P X
    (measurable_position_history_finite hconn hw hm hmin ρ χ hind hlaw))₊
  let N : ℝ≥0 := ⟨n, hn.le⟩
  let 𝒢 : Filtration ℝ≥0 mΩ := ⟨fun t ↦ ℱ (N * t),
    fun _ _ h ↦ ℱ.mono (mul_le_mul_of_nonneg_left h zero_le), fun t ↦ ℱ.le _⟩
  let U := fun i j (t : ℝ≥0) ω ↦ compensatedPhi g c w ℓ ρ (Y ω) i j t
  have hmart := martingale_compensatedPhi_bracket hconn hw hm hmin hdiff ρ χ hind hlaw
  have hu (i j : V) : Martingale (U i j) ℱ P := (hmart i j).2.2.1
  refine ⟨𝒢, fun i ↦ ?_, ?_⟩
  · have h : Martingale (fun t ↦ U i ρ (N * t)) 𝒢 P :=
      ⟨fun _ ↦ (hu i ρ).stronglyMeasurable _, fun _ _ h ↦
        (hu i ρ).condExp_ae_eq (mul_le_mul_of_nonneg_left h zero_le)⟩
    have h0 := ae_compensatedPhi_zero hconn hw hmin ρ χ hlaw i ρ
    have hcad := (hmart i ρ).2.1
    refine ⟨h.smul D, fun t ↦ ((hmart i ρ).1 (N * t)).const_mul D, ?_⟩
    filter_upwards [h0, hcad] with ω hz hf
    refine ⟨?_, isCadlag_scaled hf (show 0 < N from hn) D⟩
    change D * U i ρ (N * 0) ω = 0
    rw [mul_zero]
    exact mul_eq_zero_of_right D hz
  intro i j
  obtain ⟨-, -, -, -, A, ha, ea, pa, hxa⟩ := hmart i ρ
  obtain ⟨-, -, -, -, B, hb, eb, pb, hyb⟩ := hmart j ρ
  obtain ⟨-, -, -, -, C, he, ec, pc, hzc⟩ := hmart i j
  have hreg := ae_clock_regular hconn P χ hind hlaw
  have heq : ∀ᵐ ω ∂P, ∀ t, U i ρ t ω - U j ρ t ω = U i j t ω := by
    filter_upwards [hreg, ae_tendsto_skeleton_time_of_finite hconn hw hm hmin ρ P χ hind hlaw]
      with ω hω ht
    exact fun t ↦ compensatedPhi_sub_compensatedPhi hconn hw hmin hω.1 hdiff ht i j t.2
  obtain ⟨-, -, hp, hvar, hprod⟩ :=
    martingale_polarization (hu i ρ) (hu j ρ) ha hb he pa pb pc hxa hyb hzc heq
      (𝒢 := 𝒢) (n := N) (fun _ ↦ rfl) D
  refine ⟨_, hp, hvar, hprod, ?_⟩
  filter_upwards [hreg, ea, eb, ec] with ω hω ha' hb' hc'
  intro t
  rw [ha'.1 (N * t), hb'.1 (N * t), hc'.1 (N * t)]
  exact (integral_mixedBracket_rescaled hconn g hϑ hα ρ hω.1 hω.2 hn t.2 i j).symm

/-- The normalised martingales have vanishing jumps and approximate the transformed fluctuations
uniformly. We also bound all increments of the martingales and of their
predictable quadratic covariations on the same event of probability one.
These covariations converge uniformly in probability to the covariance
integral. We index positive scales by n + 1. -/
theorem exists_martingales_tendsto_covariation (hconn : G.Connected) (hϑ : ∀ v, 0 < ϑ v)
    (hα : 1 < α) (ρ : V) {y : ℝ → V → ℝ} (hy : Provider.IsOdeSolution ϑ α y)
    (χ : ℕ → G.Dart → ℕ → Ω → ℝ)
    (hind : ∀ n, iIndepFun (fun q : G.Dart × ℕ ↦ χ n q.1 q.2) P)
    (hlaw : ∀ n e k, HasLaw (χ n e k) (expMeasure 1) P)
    {T : ℝ} (hT : 0 < T) :
    let g := neighborSet_nonempty_of_connected hconn
    let N := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)
    let r := fun n ↦ N n ^ ((α + 1) / 2)
    let x := fun n ω (t : ℝ) v ↦ localTime g (fun u ↦ u ^ α) (fun j ↦ N n * ϑ j)
      ρ (fun e k ↦ χ (n+1) e k ω) v (N n * t) / N n
    let Z := fun n ω t ↦ fluctuationDifference α (r n) ρ (x n ω t) ϑ
    let R := fun s ↦ effectiveResistance G (fun v ↦ y s v ^ α)
    ∃ (𝒢 : ℕ → Filtration ℝ≥0 mΩ) (M : ℕ → V → ℝ≥0 → Ω → ℝ)
      (H : ℕ → V → V → ℝ≥0 → Ω → ℝ),
      (∀ n i, Martingale (M n i) (𝒢 n) P ∧ (∀ t, MemLp (M n i t) 2 P) ∧
        ∀ᵐ ω ∂P, M n i 0 ω = 0 ∧ IsCadlag (fun t ↦ M n i t ω)) ∧
      (∀ n i j, IsStronglyPredictable (𝒢 n) (H n i j) ∧
        (∀ ω, ∃ a b : ℝ≥0 → ℝ, a 0 = 0 ∧ b 0 = 0 ∧ Continuous a ∧ Continuous b ∧
          Monotone a ∧ Monotone b ∧ ∀ t, H n i j t ω = a t - b t) ∧
        Martingale (fun t ω ↦ M n i t ω * M n j t ω - H n i j t ω) (𝒢 n) P) ∧
      (∃ C > (0 : ℝ), ∀ᵐ ω ∂P, ∀ n i, ∀ t : ℝ≥0, (t : ℝ) ≤ T →
        |Z n ω t i - M n i t ω| ≤ C / r n ∧
        (0 < t → |M n i t ω - Function.leftLim (fun u ↦ M n i u ω) t| ≤ 2 * (C / r n))) ∧
      (∃ K > (0 : ℝ), ∀ᵐ ω ∂P, ∀ n i j, H n i j 0 ω = 0 ∧
        ∀ s t : ℝ≥0, s ≤ t → (t : ℝ) ≤ T →
          |H n i j t ω - H n i j s ω| ≤ K * ((t : ℝ) - s) ∧
          |M n i t ω - M n i s ω| ≤ K / r n + K * r n * ((t : ℝ) - s)) ∧
      ∀ i j, ∀ ε > (0 : ℝ), Tendsto (fun n ↦ P {ω | ∃ t : ℝ≥0, (t : ℝ) ≤ T ∧ ε <
        |H n i j t ω - ∫ s in (0 : ℝ)..(t : ℝ),
          (R s i ρ + R s j ρ - R s i j) / ∑ v, y s v ^ α|}) atTop (𝓝 0) := by
  intro g N r x Z R
  obtain ⟨p, hp⟩ := Finite.exists_min ϑ
  have hn (n : ℕ) : 0 < N n := Nat.cast_pos.mpr (Nat.succ_pos n)
  let c := fun n ↦ N n * ϑ p
  have hc (n : ℕ) : 0 < c n := mul_pos (hn n) (hϑ p)
  have hmin (n : ℕ) (i : V) : c n ≤ N n * ϑ i := mul_le_mul_of_nonneg_left (hp i) (hn n).le
  let Y := fun n ω e k ↦ χ (n+1) e k ω
  let M := fun n i (t : ℝ≥0) ω ↦ r n * N n ^ (α - 1) *
    compensatedPhi g (c n) (fun u ↦ u ^ α) (fun j ↦ N n * ϑ j) ρ (Y n ω) i ρ (N n * t)
  have ha (n : ℕ) := exists_fluctuation_bracket hconn hϑ hα ρ (χ (n+1)) (hind (n+1))
    (hlaw (n+1)) (hn n) (hc n) (hmin n)
  choose 𝒢 h𝒢 using ha
  choose H hH using fun n ↦ (h𝒢 n).2
  obtain ⟨C, hC, he⟩ := exists_power_approximation hconn g hϑ hα hT.le
  have hreg := ae_all_iff.mpr (fun n ↦ ae_clock_regular hconn P (χ n) (hind n) (hlaw n))
  have herr : ∀ᵐ ω ∂P, ∀ n i, ∀ t : ℝ≥0, (t : ℝ) ≤ T → |Z n ω t i - M n i t ω| ≤ C / r n := by
    filter_upwards [hreg] with ω hω
    exact fun n i t ht ↦ (he ρ (Y n ω) (hω (n+1)).1 (hω (n+1)).2 (N n) (c n) (hn n)
      (hc n) (hmin n) i t ⟨t.2, ht⟩).1
  refine ⟨𝒢, M, H, fun n ↦ (h𝒢 n).1, fun n i j ↦
    ⟨(hH n i j).1, (hH n i j).2.1, (hH n i j).2.2.1⟩, ⟨C, hC, ?_⟩, ?_, ?_⟩
  · have hpaths : ∀ᵐ ω ∂P, ∀ n i, IsCadlag (fun u ↦ M n i u ω) :=
      ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun i ↦
        ((h𝒢 n).1 i).2.2.mono fun _ h ↦ h.2
    filter_upwards [hreg, hpaths, herr] with ω hω hpath he'
    intro n i t ht
    have hbound (u : ℝ≥0) (hu : u ≤ t) : |Z n ω u i - M n i u ω| ≤ C / r n :=
      he' n i u (le_trans (show (u : ℝ) ≤ t from hu) ht)
    refine ⟨hbound t le_rfl, fun ht' ↦ ?_⟩
    obtain ⟨hx, hbox⟩ := continuous_rescaled_localTime g hϑ α ρ (hn n) (hω (n+1)).1
    have hf (j : V) : Continuous (fun u : ℝ≥0 ↦ fluctuationPhi α (x n ω u j)) := by
      unfold fluctuationPhi
      have hx' : Continuous (fun u : ℝ≥0 ↦ x n ω u j) :=
        (continuous_apply j).comp (hx.comp NNReal.continuous_coe)
      exact (hx'.rpow_const (fun u ↦ Or.inl
        ((hϑ j).trans_le (hbox u u.2 j).1).ne')).div_const _
    have hz : Continuous (fun u : ℝ≥0 ↦ Z n ω u i) :=
      continuous_const.mul ((((hf i).sub (hf ρ)).sub continuous_const).add continuous_const)
    exact abs_jump_le_of_continuous_approximation (hpath n i) hz ht' hbound
  · obtain ⟨B, -, hb⟩ := exists_fluctuation_increment_bounds hconn hϑ hα ρ hT
    let K := max (C + C) B
    have heq := ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun i ↦
      ae_all_iff.mpr fun j ↦ (hH n i j).2.2.2
    refine ⟨K, (add_pos hC hC).trans_le (le_max_left _ _), ?_⟩
    filter_upwards [hreg, heq, herr] with ω hω hH' he'
    intro n i j
    refine ⟨by rw [hH' n i j]; simp, ?_⟩
    intro s t hst ht
    have hst' : (s : ℝ) ≤ t := hst
    have hd := sub_nonneg.mpr hst'
    have hr : 0 < r n := Real.rpow_pos_of_pos (hn n) _
    obtain ⟨h₁, h₂⟩ := hb (Y n ω) (hω (n+1)).1 (hω (n+1)).2 (N n) (hn n)
      i j s t s.2 hst' ht
    have hBK : B ≤ K := le_max_right _ _
    constructor
    · rw [hH' n i j t, hH' n i j s]
      exact h₁.trans (mul_le_mul_of_nonneg_right hBK hd)
    · refine (abs_sub_le _ (Z n ω t i) _).trans ?_
      have ht' := (abs_sub_comm _ _).le.trans (he' n i t ht)
      have hs' := he' n i s (hst'.trans ht)
      refine (add_le_add ht' ((abs_sub_le _ (Z n ω s i) _).trans (add_le_add h₂ hs'))).trans ?_
      rw [add_comm (_ * _ * _) (C / r n), ← add_assoc, ← add_div]
      exact add_le_add (div_le_div_of_nonneg_right (le_max_left _ _) hr.le)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBK hr.le) hd)
  · intro i j ε hε
    have hlim := (tendsto_measure_integral_mixedBracket hconn hϑ hα ρ hy χ hind hlaw i j hT hε).comp
      (tendsto_add_atTop_nat 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun n ↦ measure_mono_ae ?_)
    filter_upwards [(hH n i j).2.2.2] with ω he
    rintro ⟨t, ht, h⟩
    rw [he t] at h
    exact ⟨t, ⟨t.2, ht⟩, h⟩

end NonlinearVRJP
