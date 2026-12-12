/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.FiniteBall
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Exponential clocks on directed edges

For the clock array in `paper/main.tex`, lines 225–227, we prove simultaneous
nonnegativity and divergence of the partial sums used at lines 366–369.
For a fixed edge and a fixed bound, the probability that the first `n` clocks
are all below the bound tends to zero geometrically.
-/

public section

open SimpleGraph MeasureTheory ProbabilityTheory

namespace NonlinearVRJP

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma ae_pos_of_hasLaw_expMeasure {X : Ω → ℝ} (h : HasLaw X (expMeasure 1) P) :
    ∀ᵐ ω ∂P, 0 < X ω := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [ae_iff]
  simp only [not_lt]
  rw [h.measure_eq (p := fun x ↦ x ≤ 0) measurableSet_Iic]
  change expMeasure 1 (Set.Iic 0) = 0
  rw [← ofReal_cdf, cdf_expMeasure_eq zero_lt_one]
  simp

private lemma ae_not_forall_le_of_iIndepFun {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) (expMeasure 1) P) (b : ℕ) :
    ∀ᵐ ω ∂P, ¬ ∀ k, X k ω ≤ b := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hq : expMeasure 1 (Set.Iic (b : ℝ)) < 1 := by
    rw [← ofReal_cdf, ENNReal.ofReal_lt_one, cdf_expMeasure_eq zero_lt_one,
      ite_eq_left (Nat.cast_nonneg b)]
    exact sub_lt_self _ (Real.exp_pos _)
  have hprob (i : ℕ) : P (X i ⁻¹' Set.Iic (b : ℝ)) = expMeasure 1 (Set.Iic (b : ℝ)) :=
    (hlaw i).measure_eq (p := fun x ↦ x ≤ b) measurableSet_Iic
  rw [ae_iff]
  simp only [not_not]
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
    fun n ↦ ?_) bot_le
  calc
    P {ω | ∀ k, X k ω ≤ b} ≤ P (⋂ i ∈ Finset.range n, X i ⁻¹' Set.Iic (b : ℝ)) :=
      measure_mono fun _ hω ↦ Set.mem_iInter₂.mpr fun i _ ↦ hω i
    _ = ∏ i ∈ Finset.range n, P (X i ⁻¹' Set.Iic (b : ℝ)) :=
      hindep.measure_inter_preimage_eq_mul (Finset.range n)
        (sets := fun _ ↦ Set.Iic (b : ℝ)) fun _ _ ↦ measurableSet_Iic
    _ = expMeasure 1 (Set.Iic (b : ℝ)) ^ n := by
      simp only [hprob, Finset.prod_const, Finset.card_range]

/-- Almost surely all clocks are nonnegative and the sum along each directed edge
is infinite, simultaneously on the whole graph. -/
theorem ae_clock_regular {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hχ_indep : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hχ_law : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, (∀ e k, 0 ≤ χ e k ω) ∧
      ∀ e, ¬ BddAbove (Set.range fun n : ℕ ↦ ∑ k ∈ Finset.range n, χ e k ω) := by
  have : Countable V := countable_of_connected hconn
  have : Countable G.Dart := Dart.toProd_injective.countable
  have hpos : ∀ᵐ ω ∂P, ∀ e k, 0 < χ e k ω :=
    ae_all_iff.mpr fun e ↦ ae_all_iff.mpr fun k ↦ ae_pos_of_hasLaw_expMeasure (hχ_law e k)
  have hub : ∀ᵐ ω ∂P, ∀ e, ∀ b : ℕ, ¬ ∀ k, χ e k ω ≤ b := by
    refine ae_all_iff.mpr fun e ↦ ae_all_iff.mpr fun b ↦ ?_
    have he : iIndepFun (χ e) P :=
      hχ_indep.precomp (g := fun k : ℕ ↦ (e, k)) (fun _ _ h ↦ congrArg Prod.snd h)
    exact ae_not_forall_le_of_iIndepFun he (hχ_law e) b
  filter_upwards [hpos, hub] with ω hω hω'
  refine ⟨fun e k ↦ (hω e k).le, fun e ⟨B, hB⟩ ↦ ?_⟩
  obtain ⟨b, hb⟩ := exists_nat_gt B
  refine hω' e b fun k ↦ ?_
  calc
    χ e k ω ≤ ∑ i ∈ Finset.range (k + 1), χ e i ω := by
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ (hω e i).le)
    _ ≤ B := hB (Set.mem_range_self (k + 1))
    _ ≤ b := hb.le

end NonlinearVRJP
