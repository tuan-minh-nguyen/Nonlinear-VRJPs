/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.LocalTimeStability
import NonlinearVRJP.Analysis.Averaging
import NonlinearVRJP.Analysis.JumpError
import NonlinearVRJP.Analysis.RescaledPaths
import NonlinearVRJP.Construction.IntegratedRate
import NonlinearVRJP.Localisation.Visits
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Law of large numbers for the local times

Source: `paper/main.tex`, lines 153–164 and 2238–2242. We prove the qualitative
averaging estimate directly from the exponential clocks. On each directed edge we
approximate the integrated rate by the number of crossings, uniformly up to time
`nT`. We then apply the Poisson equation on short intervals and the deterministic
Grönwall bound. This proof does not require the second moment estimate of Lemma 6.1.
-/

public section

noncomputable section

open SimpleGraph MeasureTheory ProbabilityTheory Filter Topology Set
namespace NonlinearVRJP.Provider

section
variable {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [G.LocallyFinite]

/-- The rescaled paths stay in the deterministic box of Section 6, preserve total
local time and have increments between zero and the elapsed time. -/
theorem rescaled_path_properties (hconn : G.Connected)
    {ϑ : V → ℝ} (hϑ : ∀ v, 0 < ϑ v) {α : ℝ} (hα : 1 < α) (ρ : V)
    {χ : G.Dart → ℕ → ℝ} (hχ : ∀ e k, 0 ≤ χ e k)
    (hdiv : ∀ e, ¬ BddAbove (Set.range fun n ↦ ∑ k ∈ Finset.range n, χ e k))
    {r : ℝ} (hr : 0 < r) (T : ℝ) :
    let x : ℝ → V → ℝ := fun t v ↦ localTime (neighborSet_nonempty_of_connected hconn)
      (fun u ↦ u ^ α) (fun i ↦ r * ϑ i) ρ χ v (r * t) / r
    x 0 = ϑ ∧
    (∀ t ∈ Icc 0 T, ∀ v, x t v ∈ Icc (ϑ v) (ϑ v + T)) ∧
    (∀ t ∈ Icc 0 T, ∑ v, x t v = ∑ v, ϑ v + t) ∧
    (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → ∀ v, x t v - x s v ∈ Icc 0 (t - s)) := by
  let g := neighborSet_nonempty_of_connected hconn
  let w : ℝ → ℝ := fun u ↦ u ^ α
  let l : V → ℝ := fun i ↦ r * ϑ i
  obtain ⟨i, hi⟩ := Finite.exists_min l
  have hpos : 0 < l i := mul_pos hr (hϑ i)
  have hw : ∀ t, l i ≤ t → 0 < w t := fun t ht ↦ Real.rpow_pos_of_pos (hpos.trans_le ht) _
  have hm : MonotoneOn w (Ici (l i)) := fun _ hu _ _ huv ↦
    Real.rpow_le_rpow (hpos.le.trans hu) huv (zero_le_one.trans hα.le)
  have htend : Tendsto (fun n ↦ (skeleton g w l ρ χ n).time) atTop atTop :=
    tendsto_skeleton_time_of_finite_range hw hm hi hχ hdiv (Set.toFinite _)
  have hb := (continuous_rescaled_localTime g hϑ α ρ hr hχ).2
  intro x
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext v
    exact le_antisymm (by simpa only [add_zero] using (hb 0 le_rfl v).2) (hb 0 le_rfl v).1
  · intro t ht v
    exact ⟨(hb t ht.1 v).1, (hb t ht.1 v).2.trans (add_le_add le_rfl ht.2)⟩
  · intro t ht
    dsimp only [x]
    rw [← Finset.sum_div, sum_localTime hw hi hχ htend (mul_nonneg hr.le ht.1)]
    dsimp only [l]
    rw [← Finset.mul_sum, ← mul_add, mul_div_cancel_left₀ _ hr.ne']
  · intro s _ t _ hst v
    have h := localTime_sub_mem_Icc (hG := g) (ρ := ρ) hw hi hχ v
      (mul_le_mul_of_nonneg_left hst hr.le)
    dsimp only [x]
    rw [← sub_div]
    exact ⟨div_nonneg h.1 hr.le, (div_le_iff₀' hr).mpr (by rw [mul_sub]; exact h.2)⟩

end

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- **Theorem 1.3, (gff:lln)** (paper, lines 153–164). -/
theorem tendsto_rescaled_localTime [Fintype V] [Nontrivial V] (hconn : G.Connected)
    (ϑ : V → ℝ) (hϑ : ∀ v, 0 < ϑ v) (α : ℝ) (hα : 1 < α) (ρ : V)
    (y : ℝ → V → ℝ) (hy0 : y 0 = ϑ)
    (hy : ∀ t, 0 ≤ t → HasDerivWithinAt y (fun v ↦ y t v ^ α / ∑ u, y t u ^ α) (Set.Ici 0) t)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : ℕ → G.Dart → ℕ → Ω → ℝ)
    (hχ_indep : ∀ n, iIndepFun (fun p : G.Dart × ℕ ↦ χ n p.1 p.2) P)
    (hχ_law : ∀ n e k, HasLaw (χ n e k) (expMeasure 1) P)
    (T : ℝ) (hT : 0 < T) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P {ω | ∃ v, ∃ t ∈ Set.Icc 0 T, ε <
      |localTime (neighborSet_nonempty_of_connected hconn) (fun s ↦ s ^ α)
          (fun v ↦ (n : ℝ) * ϑ v) ρ (fun e k ↦ χ n e k ω) v (n * t) / n - y t v|})
      atTop (𝓝 0) := by
  classical
  refine tendsto_measure_rescaled_localTime_of_residual hconn hϑ α ρ hy0 hy P χ
    hχ_indep hχ_law T ε hε ?_
  intro j ζ hζ
  obtain ⟨δ, hδ, havg⟩ := exists_delta_of_generator_bound hconn ϑ hϑ α T hT j ζ hζ
  obtain ⟨i, hi⟩ := Finite.exists_max ϑ
  let C := ϑ i + T
  have hC : 0 < C := add_pos (hϑ i) hT
  have hbox (u : V) : ϑ u + T ≤ C := add_le_add (hi u) le_rfl
  have ha := zero_lt_one.trans hα
  let η := δ / (8 * ((Fintype.card G.Dart : ℝ) + 1))
  have hη : 0 < η := by unfold η; positivity
  have hprob := tendsto_measure_clock_count_error hconn P χ hχ_indep hχ_law ha hC hT hη
  have hR : Tendsto (fun n : ℕ ↦ (n : ℝ) * n ^ α) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
      ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)
  have hsmall : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) * n ^ α)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hR
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprob
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), hsmall.eventually (gt_mem_nhds (half_pos hδ))]
    with n hn hscale
  have hr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  apply measure_mono_ae
  filter_upwards [ae_clock_regular hconn P (χ n) (hχ_indep n) (hχ_law n)] with ω hω
  rintro ⟨t, ht, hbad⟩
  by_contra h
  obtain ⟨H, hH, hgen⟩ := exists_rescaled_rate_of_clock_count_bound hconn hϑ hα ρ
    hω.1 hω.2 hr hT hC hbox hδ hscale.le (fun e m z hl hu hz ↦
      le_of_not_gt fun he ↦ h ⟨e, m, z, hl, hu, hz, he⟩)
  obtain ⟨h₀, hb, hsum, hinc⟩ := rescaled_path_properties hconn hϑ hα ρ hω.1 hω.2 hr T
  exact hbad.not_ge (havg _ H h₀ hb hsum hinc hH hgen t ht)

end NonlinearVRJP.Provider
