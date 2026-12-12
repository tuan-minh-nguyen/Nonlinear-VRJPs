/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.PowerApproximation
public import NonlinearVRJP.Construction.ClockCompletion
import NonlinearVRJP.Poisson.PairConditions
import NonlinearVRJP.Analysis.QuantitativeMaximal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A second moment estimate for the transformed local times

For the quantitative bounds in `paper/main.tex`, lines 2205–2241, we work
with the compensated potentials of lines 2251–2268. We estimate the second
moment of their maximum by the predictable quadratic variation. We then
bound the fluctuations simultaneously at all vertices.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem exists_scaled_maximum_of_bracket {ℱ : Filtration ℝ≥0 mΩ}
    {M A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {C D : ℝ}
    (hM : Martingale M ℱ P) (h₂ : ∀ u, MemLp (M u) 2 P)
    (hp : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ M t ω))
    (hA : Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) ℱ P)
    (h₀ : ∀ᵐ ω ∂P, M 0 ω = 0) (ha : ∀ᵐ ω ∂P, A 0 ω = 0)
    (hD : 0 < D) (hb : ∀ᵐ ω ∂P, D ^ 2 * |A T ω| ≤ C) :
    ∃ B : Ω → ℝ, Integrable (fun ω ↦ B ω ^ 2) P ∧
      (∫ ω, B ω ^ 2 ∂P) ≤ 4 * C ∧ ∀ᵐ ω ∂P, ∀ t ≤ T, |D * M t ω| ≤ B ω := by
  have hmean : (∫ ω, M T ω ^ 2 - A T ω ∂P) = 0 := by
    have h : (∫ ω, M 0 ω ^ 2 - A 0 ω ∂P) = ∫ ω, M T ω ^ 2 - A T ω ∂P := by
      simpa using hA.setIntegral_eq (bot_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
    rw [← h]
    refine (integral_congr_ae ?_).trans (integral_zero Ω ℝ)
    filter_upwards [h₀, ha] with ω hm he
    simp [hm, he]
  have hterm : D ^ 2 * (∫ ω, M T ω ^ 2 ∂P) ≤ C := by
    rw [← integral_const_mul]
    have hi := ((hA.integrable T).const_mul (D ^ 2)).add (integrable_const C)
    refine (integral_mono_ae ((h₂ T).integrable_sq.const_mul _) hi ?_).trans_eq ?_
    · filter_upwards [hb] with ω hw
      change D ^ 2 * M T ω ^ 2 ≤ D ^ 2 * (M T ω ^ 2 - A T ω) + C
      linarith only [(mul_le_mul_of_nonneg_left (le_abs_self (A T ω)) (sq_nonneg D)).trans hw]
    · rw [integral_add' ((hA.integrable T).const_mul _) (integrable_const C),
        integral_const_mul, hmean]
      simp
  obtain ⟨Z, hZ, hz, hmax⟩ := exists_martingale_maximum_sq_le hM h₂ hp T
  refine ⟨fun ω ↦ D * Z ω, ?_, ?_, ?_⟩
  · simp only [mul_pow]
    exact hZ.const_mul _
  · simp only [mul_pow, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hz (sq_nonneg D)).trans ?_
    linarith only [hterm]
  · filter_upwards [hmax] with ω hw
    intro t ht
    rw [abs_mul, abs_of_pos hD]
    exact mul_le_mul_of_nonneg_left (hw t ht) hD.le

omit [IsProbabilityMeasure P] in
private theorem integral_sq_of_completion (B : Ω → ℝ)
    (hi : Integrable (fun ω : NullMeasurableSpace Ω P ↦ B ω ^ 2) P.completion) :
    Integrable (fun ω ↦ B ω ^ 2) P ∧
      (∫ ω, B ω ^ 2 ∂P) = ∫ ω : NullMeasurableSpace Ω P, B ω ^ 2 ∂P.completion := by
  let f := fun ω ↦ B ω ^ 2
  let g := fun ω : NullMeasurableSpace Ω P ↦ B ω ^ 2
  have hf : AEMeasurable f P :=
    NullMeasurable.aemeasurable hi.aemeasurable.nullMeasurable.measurable_of_complete
  have hg : AEMeasurable g P.completion := hi.aemeasurable
  have he : P.map f = P.completion.map g := by
    ext s hs
    rw [Measure.map_apply_of_aemeasurable hf hs, Measure.map_apply_of_aemeasurable hg hs]
    rfl
  constructor
  · apply (integrable_map_measure (g := id) measurable_id.aestronglyMeasurable hf).mp
    rw [he]
    exact (integrable_map_measure measurable_id.aestronglyMeasurable hg).mpr hi
  · exact (integral_map hf measurable_id.aestronglyMeasurable).symm.trans
      (he ▸ integral_map hg measurable_id.aestronglyMeasurable)

variable {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [G.LocallyFinite]
  {ϑ : V → ℝ} {α T : ℝ}

omit [Nontrivial V] in
private theorem exists_vector_bound {C : ℝ} (B : V → Ω → ℝ)
    (hi : ∀ i, Integrable (fun ω ↦ B i ω ^ 2) P)
    (hb : ∀ i, (∫ ω, B i ω ^ 2 ∂P) ≤ 4 * C) :
    ∃ W : Ω → ℝ, Integrable (fun ω ↦ W ω ^ 2) P ∧
      (∫ ω, W ω ^ 2 ∂P) ≤ 2 * C ^ 2 + 2 * (Fintype.card V * (4 * C)) ∧
      ∀ ω, 0 ≤ W ω ∧ ∀ i, C + B i ω ≤ W ω := by
  let S := fun ω ↦ ∑ i, B i ω ^ 2
  have hs : Integrable S P := integrable_finsetSum _ fun i _ ↦ hi i
  have hpos (ω : Ω) : 0 ≤ 2 * C ^ 2 + 2 * S ω := by
    dsimp [S]
    positivity
  refine ⟨fun ω ↦ √(2 * C ^ 2 + 2 * S ω), ?_, ?_, ?_⟩
  · simp only [Real.sq_sqrt (hpos _)]
    exact (integrable_const _).add (hs.const_mul _)
  · simp only [Real.sq_sqrt (hpos _)]
    rw [integral_add (integrable_const _) (hs.const_mul _), integral_const_mul 2 S]
    have h : (∫ ω, S ω ∂P) ≤ Fintype.card V * (4 * C) := by
      dsimp only [S]
      rw [integral_finsetSum _ (fun i _ ↦ hi i)]
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hb i)
    simp only [integral_const, probReal_univ, one_smul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 2 by norm_num))
  · intro ω
    refine ⟨Real.sqrt_nonneg _, fun i ↦ Real.le_sqrt_of_sq_le ?_⟩
    have h : B i ω ^ 2 ≤ S ω :=
      Finset.single_le_sum (f := fun j ↦ B j ω ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    nlinarith only [h, sq_nonneg (C - B i ω)]

/-- Uniform second moment bound for the transformed fluctuations on [0,T].
For each scale and each array of independent exponential clocks, one random
variable B bounds all coordinates simultaneously at all times. -/
theorem exists_fluctuation_second_moment (hconn : G.Connected)
    (hϑ : ∀ v, 0 < ϑ v) (hα : 1 < α) (hT : 0 ≤ T) (ρ : V) :
    ∃ C > (0 : ℝ), ∀ (n : ℝ), 1 ≤ n → ∀ (χ : G.Dart → ℕ → Ω → ℝ),
    iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P →
    (∀ e k, HasLaw (χ e k) (expMeasure 1) P) →
    let g := neighborSet_nonempty_of_connected hconn
    let x := fun ω t v ↦ localTime g (fun u ↦ u ^ α) (fun j ↦ n * ϑ j)
      ρ (fun e k ↦ χ e k ω) v (n * t) / n
    let r := n ^ ((α + 1) / 2)
    ∃ B : Ω → ℝ, Integrable (fun ω ↦ B ω ^ 2) P ∧ (∫ ω, B ω ^ 2 ∂P) ≤ C ∧
      ∀ᵐ ω ∂P, 0 ≤ B ω ∧ ∀ i, ∀ t ∈ Icc 0 T,
        |fluctuationDifference α r ρ (x ω t) ϑ i| ≤ B ω := by
  classical
  let : MeasurableSpace V := ⊤
  let : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  obtain ⟨C, hC, ha⟩ := exists_power_approximation hconn
    (neighborSet_nonempty_of_connected hconn) hϑ hα hT
  refine ⟨2 * C ^ 2 + 2 * (Fintype.card V * (4 * C)), by positivity, ?_⟩
  intro n hn₁ χ hind hlaw g x r
  have hn : 0 < n := zero_lt_one.trans_le hn₁
  have hr : 1 ≤ r := Real.one_le_rpow hn₁ (by linarith)
  let w := fun u : ℝ ↦ u ^ α
  let ℓ := fun v ↦ n * ϑ v
  obtain ⟨j, hj⟩ := Finite.exists_min ℓ
  let c := ℓ j
  have hc : 0 < c := mul_pos hn (hϑ j)
  have hw (s : ℝ) (hs : c ≤ s) : 0 < w s := Real.rpow_pos_of_pos (hc.trans_le hs) _
  have hm : MonotoneOn w (Ici c) :=
    fun _ hu _ _ huv ↦ Real.rpow_le_rpow (hc.le.trans hu) huv (zero_le_one.trans hα.le)
  have hdiff : ContDiffOn ℝ 1 w (Ici c) :=
    contDiffOn_id.rpow_const_of_ne (fun _ hu ↦ (hc.trans_le hu).ne')
  let U : ℝ≥0 := ⟨n * T, mul_nonneg hn.le hT⟩
  let D := r * n ^ (α - 1)
  have hD : 0 < D := mul_pos (Real.rpow_pos_of_pos hn _) (Real.rpow_pos_of_pos hn _)
  let χ' : G.Dart → ℕ → NullMeasurableSpace Ω P → ℝ := χ
  let Y := fun (ω : NullMeasurableSpace Ω P) e k ↦ χ' e k ω
  obtain ⟨hi, hl⟩ := clock_law_completion hind (fun q ↦ hlaw q.1 q.2)
  have hl' (e k) : HasLaw (χ' e k) (expMeasure 1) P.completion := hl (e, k)
  have hreg := ae_clock_regular hconn P.completion χ' hi hl'
  have hcoord (i : V) : ∃ B : Ω → ℝ, Integrable (fun ω ↦ B ω ^ 2) P ∧
      (∫ ω, B ω ^ 2 ∂P) ≤ 4 * C ∧ ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
        |fluctuationDifference α r ρ (x ω t) ϑ i| ≤ C + B ω := by
    let M := fun (u : ℝ≥0) ω ↦ compensatedPhi g c w ℓ ρ (Y ω) i ρ u
    let A := fun (u : ℝ≥0) ω ↦ ∫ s in (0 : ℝ)..(u : ℝ), bracketIntegrand g w ℓ ρ (Y ω) i ρ s
    obtain ⟨h₂, hp, hmM, hmA, -⟩ :=
      martingale_compensatedPhi_bracket hconn hw hm hj hdiff ρ χ' hi hl' i ρ
    have hzero : ∀ᵐ ω ∂P.completion, M 0 ω = 0 := ae_compensatedPhi_zero hconn hw hj ρ χ' hl' i ρ
    have ha0 : ∀ᵐ ω ∂P.completion, A 0 ω = 0 := Eventually.of_forall fun ω ↦ by simp [A]
    have hb : ∀ᵐ ω ∂P.completion, D ^ 2 * |A U ω| ≤ C := by
      filter_upwards [hreg] with ω hω
      exact (ha ρ (Y ω) hω.1 hω.2 n c hn hc hj i T ⟨hT, le_rfl⟩).2
    obtain ⟨B, hB, he, hmax⟩ := exists_scaled_maximum_of_bracket (M := M) (A := A)
      (T := U) hmM h₂ hp hmA hzero ha0 hD hb
    obtain ⟨hB', he'⟩ := integral_sq_of_completion (P := P) B hB
    refine ⟨B, hB', he'.trans_le he, ?_⟩
    have h : ∀ᵐ ω ∂P.completion, ∀ t ∈ Icc 0 T,
        |fluctuationDifference α r ρ (x ω t) ϑ i| ≤ C + B ω := by
      filter_upwards [hreg, hmax] with ω hω hmax'
      intro t ht
      let u : ℝ≥0 := ⟨n * t, mul_nonneg hn.le ht.1⟩
      have hu : u ≤ U := mul_le_mul_of_nonneg_left ht.2 hn.le
      have he : |fluctuationDifference α r ρ (x ω t) ϑ i - D * M u ω| ≤ C / r :=
        (ha ρ (Y ω) hω.1 hω.2 n c hn hc hj i t ht).1
      have hsub := abs_sub_abs_le_abs_sub (fluctuationDifference α r ρ (x ω t) ϑ i) (D * M u ω)
      linarith only [hsub.trans he, div_le_self hC.le hr, hmax' u hu]
    exact h
  choose B hB he hmax using hcoord
  obtain ⟨W, hW, hbound, hw'⟩ := exists_vector_bound B hB he
  refine ⟨W, hW, hbound, ?_⟩
  filter_upwards [ae_all_iff.mpr hmax] with ω hω
  exact ⟨(hw' ω).1, fun i t ht ↦ (hω i t ht).trans ((hw' ω).2 i)⟩

end NonlinearVRJP
