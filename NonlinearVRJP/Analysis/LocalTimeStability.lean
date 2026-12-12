/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.OdeStability
public import NonlinearVRJP.Construction.LocalTime
public import NonlinearVRJP.Construction.ClockLaw

/-!
# Rescaled local times and the integral equation

Source: `paper/main.tex`, lines 153–164, 2202–2203 and 2238–2242.

We compare the probability of a uniform deviation in Theorem 1.3 with the sum over
vertices of the probabilities of deviations in (gff:odeapprox). The comparison holds
for outer measures. It does not require measurability of a supremum over time.
The averaging estimate itself remains a separate step.
-/

public section

noncomputable section

open SimpleGraph MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace NonlinearVRJP

variable {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [G.LocallyFinite]

/-- The rescaled local times are continuous and stay in the box used for the
Lipschitz estimate, for every nonnegative clock array and every positive scale. -/
theorem continuous_rescaled_localTime (hG : ∀ v, (G.neighborSet v).Nonempty)
    {ϑ : V → ℝ} (hϑ : ∀ v, 0 < ϑ v) (α : ℝ) (ρ : V) {r : ℝ} (hr : 0 < r)
    {χ : G.Dart → ℕ → ℝ} (hχ : ∀ e k, 0 ≤ χ e k) :
    let x : ℝ → V → ℝ := fun t v ↦
      localTime hG (fun s ↦ s ^ α) (fun u ↦ r * ϑ u) ρ χ v (r * t) / r
    Continuous x ∧ ∀ t, 0 ≤ t → ∀ v, x t v ∈ Icc (ϑ v) (ϑ v + t) := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image ϑ Finset.univ_nonempty
  have hmin (v : V) : r * ϑ i ≤ r * ϑ v :=
    mul_le_mul_of_nonneg_left (hi v (Finset.mem_univ v)) hr.le
  have hw (s : ℝ) (hs : r * ϑ i ≤ s) : 0 < s ^ α :=
    Real.rpow_pos_of_pos ((mul_pos hr (hϑ i)).trans_le hs) _
  constructor
  · refine continuous_pi fun v ↦ ?_
    have hc := (lipschitzWith_localTime (hG := hG) (ρ := ρ) hw hmin hχ v).continuous
    exact (hc.comp (continuous_const.mul continuous_id)).div_const r
  · intro t ht v
    have h := localTime_mem_Icc (hG := hG) (ρ := ρ) hw hmin hχ v (mul_nonneg hr.le ht)
    exact ⟨(le_div_iff₀' hr).mpr h.1, (div_le_iff₀' hr).mpr (by rw [mul_add]; exact h.2)⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- One constant suffices for every positive scale, initial vertex, clock law as in
Section 2 and error tolerance. Each summand concerns only one vertex. -/
theorem exists_measure_rescaled_localTime_le (hconn : G.Connected)
    {ϑ : V → ℝ} (hϑ : ∀ v, 0 < ϑ v) (α T : ℝ)
    {y : ℝ → V → ℝ} (hy₀ : y 0 = ϑ)
    (hy : ∀ t, 0 ≤ t → HasDerivWithinAt y
      (fun v ↦ y t v ^ α / ∑ u, y t u ^ α) (Ici 0) t)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ),
      iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P →
      (∀ e k, HasLaw (χ e k) (expMeasure 1) P) →
      ∀ r > (0 : ℝ), ∀ ε > (0 : ℝ),
        let x : Ω → ℝ → V → ℝ := fun ω t v ↦
          localTime (neighborSet_nonempty_of_connected hconn) (fun s ↦ s ^ α)
            (fun u ↦ r * ϑ u) ρ (fun e k ↦ χ e k ω) v (r * t) / r
        P {ω | ∃ v, ∃ t ∈ Icc 0 T, ε < |x ω t v - y t v|} ≤
          ∑ v, P {ω | ∃ t ∈ Icc 0 T, ε / C <
            |x ω t v - ϑ v - ∫ s in (0 : ℝ)..t, x ω s v ^ α / ∑ u, x ω s u ^ α|} := by
  obtain ⟨C, hC, hgr⟩ := exists_bound_of_ode_residual hϑ α T
  refine ⟨C, hC, ?_⟩
  intro ρ χ hχ_indep hχ_law r hr ε hε x
  let A (v : V) := {ω | ∃ t ∈ Icc 0 T, ε / C <
    |x ω t v - ϑ v - ∫ s in (0 : ℝ)..t, x ω s v ^ α / ∑ u, x ω s u ^ α|}
  refine le_trans (measure_mono_ae ?_) (measure_iUnion_fintype_le P A)
  filter_upwards [ae_clock_regular hconn P χ hχ_indep hχ_law] with ω hω
  rintro ⟨v, t, ht, hbad⟩
  by_contra h
  obtain ⟨hc, hb⟩ := continuous_rescaled_localTime
    (neighborSet_nonempty_of_connected hconn) hϑ α ρ hr hω.1
  have hle := hgr y hy₀ hy (x ω) hc.continuousOn
    (fun s hs u ↦ ⟨(hb s hs.1 u).1, (hb s hs.1 u).2.trans (add_le_add_right hs.2 _)⟩)
    (ε / C) (div_pos hε hC).le
    (fun u s hs ↦ le_of_not_gt fun hgt ↦ h (mem_iUnion.mpr ⟨u, s, hs, hgt⟩)) v t ht
  rw [mul_div_cancel₀ _ hC.ne'] at hle
  exact hbad.not_ge hle

/-- Reduction for the LLN. The remaining hypothesis is convergence in probability
of the integral residual for each fixed vertex, as in (gff:odeapprox). -/
theorem tendsto_measure_rescaled_localTime_of_residual (hconn : G.Connected)
    {ϑ : V → ℝ} (hϑ : ∀ v, 0 < ϑ v) (α : ℝ) (ρ : V)
    {y : ℝ → V → ℝ} (hy₀ : y 0 = ϑ)
    (hy : ∀ t, 0 ≤ t → HasDerivWithinAt y
      (fun v ↦ y t v ^ α / ∑ u, y t u ^ α) (Ici 0) t)
    (P : Measure Ω) [IsProbabilityMeasure P] (χ : ℕ → G.Dart → ℕ → Ω → ℝ)
    (hχ_indep : ∀ n, iIndepFun (fun p : G.Dart × ℕ ↦ χ n p.1 p.2) P)
    (hχ_law : ∀ n e k, HasLaw (χ n e k) (expMeasure 1) P)
    (T : ℝ) (ε : ℝ) (hε : 0 < ε) :
    let x : ℕ → Ω → ℝ → V → ℝ := fun n ω t v ↦
      localTime (neighborSet_nonempty_of_connected hconn) (fun s ↦ s ^ α)
        (fun u ↦ (n : ℝ) * ϑ u) ρ (fun e k ↦ χ n e k ω) v (n * t) / n
    (∀ v, ∀ δ > (0 : ℝ), Tendsto (fun n ↦ P {ω | ∃ t ∈ Icc 0 T, δ <
      |x n ω t v - ϑ v - ∫ s in (0 : ℝ)..t, x n ω s v ^ α / ∑ u, x n ω s u ^ α|})
      atTop (𝓝 0)) →
    Tendsto (fun n ↦ P {ω | ∃ v, ∃ t ∈ Icc 0 T, ε < |x n ω t v - y t v|}) atTop (𝓝 0) := by
  intro x havg
  obtain ⟨C, hC, hbound⟩ := exists_measure_rescaled_localTime_le hconn hϑ α T hy₀ hy P
  have hsum := tendsto_finsetSum Finset.univ (fun v _ ↦ havg v (ε / C) (div_pos hε hC))
  rw [Finset.sum_const_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact hbound ρ (χ n) (hχ_indep n) (hχ_law n) n (Nat.cast_pos.mpr hn) ε hε

end NonlinearVRJP
