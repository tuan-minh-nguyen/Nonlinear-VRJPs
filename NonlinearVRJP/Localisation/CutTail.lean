/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential tail at the first exit

For Proposition 3.3 (`paper/main.tex`, lines 479–531), we sum the one-step
estimates up to a fixed jump number. When the local time at exit exceeds b,
its increments clipped to [a,b] sum to b − a before exit. We compare the tail
probabilities at a and b, then iterate over equal subdivisions of [0,t].
-/

public section

open Set Filter MeasureTheory Topology
open scoped Function

namespace NonlinearVRJP

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma cut_tail_iteration {R : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ a b, 0 ≤ a → a ≤ b → c * (b - a) * R b + R b ≤ R a) (t : ℝ) (ht : 0 ≤ t) :
    R t ≤ Real.exp (-(c * t)) * R 0 := by
  have hlim := (Real.tendsto_one_add_div_pow_exp (c * t)).mul_const (R t)
  have hbound : Real.exp (c * t) * R t ≤ R 0 := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hiter (m : ℕ) : (1 + c * t / n) ^ m * R (m * (t / n)) ≤ R 0 := by
      induction m with
      | zero => simp
      | succ m ih =>
        have hg : 0 ≤ t / n := div_nonneg ht hn'.le
        have hm : 0 ≤ (m : ℝ) * (t / n) := mul_nonneg (Nat.cast_nonneg _) hg
        have hs := h _ _ hm (le_add_of_nonneg_right (a := (m : ℝ) * (t / n)) hg)
        rw [add_sub_cancel_left, ← mul_div_assoc, ← add_one_mul, add_comm _ (1 : ℝ)] at hs
        rw [Nat.cast_succ, add_one_mul, pow_succ, mul_assoc]
        exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans ih
    simpa only [mul_div_cancel₀ _ hn'.ne'] using hiter n
  rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hbound

private def cutExitBy (E : ℕ → Set Ω) (U : ℕ → Ω → ℝ) (N : ℕ) (t : ℝ) : Set Ω :=
  ⋃ n ∈ Finset.range N, E (n+1) ∩ {ω | t < U (n+1) ω}

private lemma cutExitBy_meas {P : Measure Ω} {E : ℕ → Set Ω} {U : ℕ → Ω → ℝ}
    (hE : ∀ n, NullMeasurableSet (E n) P) (hU : ∀ n, AEMeasurable (U n) P)
    (N : ℕ) (t : ℝ) : NullMeasurableSet (cutExitBy E U N t) P :=
  NullMeasurableSet.iUnion fun n ↦ NullMeasurableSet.iUnion fun _ ↦
    (hE (n+1)).inter (nullMeasurableSet_lt aemeasurable_const (hU (n+1)))

private lemma cut_occupation_lower (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Set Ω) (U : ℕ → Ω → ℝ)
    (hE : ∀ n, NullMeasurableSet (E n) P) (hU : ∀ n, AEMeasurable (U n) P)
    (hd : Pairwise (Disjoint on E))
    (hm : ∀ᵐ ω ∂P, U 0 ω = 0 ∧ Monotone (fun n ↦ U n ω))
    (N : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * P.real (cutExitBy E U N b) ≤
      ∑ n ∈ Finset.range N, ∫ ω in {ω | ∀ m ≤ n, ω ∉ E m},
        (max a (min b (U (n+1) ω)) - max a (min b (U n ω))) ∂P := by
  let A (n : ℕ) := {ω | ∀ m ≤ n, ω ∉ E m}
  let V := fun n ω ↦ max a (min b (U n ω))
  let D := fun n ↦ (A n).indicator (fun ω ↦ V (n+1) ω - V n ω)
  have hA (n : ℕ) : NullMeasurableSet (A n) P := by
    simp only [A, Set.ofPred_forall]
    exact NullMeasurableSet.iInter fun m ↦ NullMeasurableSet.iInter fun _ ↦ (hE m).compl
  have hV (n : ℕ) : Integrable (V n) P := by
    have hm' : AEMeasurable (V n) P :=
      aemeasurable_const.max (aemeasurable_const.min (hU n))
    refine Integrable.of_bound hm'.aestronglyMeasurable b (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (ha.trans (le_max_left _ _))]
    exact max_le hab (min_le_left _ _)
  have hD (n : ℕ) (_ : n ∈ Finset.range N) : Integrable (D n) P :=
    ((hV (n+1)).sub (hV n)).indicator₀ (hA n)
  have hB := cutExitBy_meas hE hU N b
  calc
    _ = ∫ ω, (cutExitBy E U N b).indicator (fun _ ↦ b - a) ω ∂P := by
      rw [integral_indicator₀ hB, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω, ∑ n ∈ Finset.range N, D n ω ∂P := by
      refine integral_mono_ae ((integrable_const _).indicator₀ hB)
        (integrable_finsetSum _ hD) ?_
      filter_upwards [hm] with ω hω
      have hpos (n : ℕ) : 0 ≤ D n ω := by
        unfold D
        by_cases h : ω ∈ A n
        · rw [indicator_of_mem h]
          exact sub_nonneg.mpr (max_le_max le_rfl
            (min_le_min le_rfl (hω.2 (Nat.le_succ n))))
        · rw [indicator_of_notMem h]
      by_cases h : ω ∈ cutExitBy E U N b
      · rw [indicator_of_mem h]
        obtain ⟨m, hm', hE', hb⟩ := mem_iUnion₂.mp h
        change b < U (m+1) ω at hb
        have hs : Finset.range (m+1) ⊆ Finset.range N :=
          Finset.range_mono (Finset.mem_range.mp hm')
        refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun n _ _ ↦ hpos n))
        have he (n : ℕ) (hn : n ∈ Finset.range (m+1)) :
            D n ω = V (n+1) ω - V n ω := by
          refine indicator_of_mem (show ω ∈ A n from ?_) _
          intro j hj hj'
          exact Set.disjoint_left.mp (hd (ne_of_lt (hj.trans_lt (Finset.mem_range.mp hn)))) hj' hE'
        rw [Finset.sum_congr rfl he, Finset.sum_range_sub (fun n ↦ V n ω)]
        simp only [V, hω.1, min_eq_left (le_of_lt hb), max_eq_right hab,
          min_eq_right (ha.trans hab), max_eq_left ha]
        exact le_rfl
      · rw [indicator_of_notMem h]
        exact Finset.sum_nonneg (fun n _ ↦ hpos n)
    _ = _ := by
      rw [integral_finsetSum _ hD]
      exact Finset.sum_congr rfl fun n _ ↦ integral_indicator₀ (hA n)

private lemma cut_exit_strip (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Set Ω) (U : ℕ → Ω → ℝ)
    (hE : ∀ n, NullMeasurableSet (E n) P) (hU : ∀ n, AEMeasurable (U n) P)
    (hd : Pairwise (Disjoint on E)) (N : ℕ) {a b : ℝ} (hab : a ≤ b) :
    (∑ n ∈ Finset.range N,
      P.real (E (n+1) ∩ {ω | a < U (n+1) ω ∧ U (n+1) ω ≤ b})) +
      P.real (cutExitBy E U N b) ≤ P.real (cutExitBy E U N a) := by
  let A := fun n ↦ E (n+1) ∩ {ω | a < U (n+1) ω ∧ U (n+1) ω ≤ b}
  have ha (n : ℕ) : NullMeasurableSet (A n) P :=
    (hE _).inter ((nullMeasurableSet_lt aemeasurable_const (hU _)).inter
      (nullMeasurableSet_le (hU _) aemeasurable_const))
  have hd' : Pairwise (Disjoint on A) :=
    fun _ _ h ↦ (hd (Nat.succ_ne_succ_iff.mpr h)).mono inter_subset_left inter_subset_left
  have hs : Disjoint (⋃ n ∈ Finset.range N, A n) (cutExitBy E U N b) := by
    refine disjoint_left.mpr ?_
    intro ω h₁ h₂
    obtain ⟨m, _, hm, _, hm'⟩ := mem_iUnion₂.mp h₁
    obtain ⟨n, _, hn, hn'⟩ := mem_iUnion₂.mp h₂
    have he : m = n := by
      by_contra hne
      exact disjoint_left.mp (hd (Nat.succ_ne_succ_iff.mpr hne)) hm hn
    subst m
    exact (not_lt_of_ge hm') hn'
  have hu : (⋃ n ∈ Finset.range N, A n) ∪ cutExitBy E U N b ⊆ cutExitBy E U N a := by
    rintro ω (h|h)
    · obtain ⟨n, hn, he, hω, -⟩ := mem_iUnion₂.mp h
      exact mem_iUnion₂.mpr ⟨n, hn, he, hω⟩
    · obtain ⟨n, hn, he, hω⟩ := mem_iUnion₂.mp h
      exact mem_iUnion₂.mpr ⟨n, hn, he, hab.trans_lt hω⟩
  have h := measureReal_mono (μ := P) hu
  rw [measureReal_union₀ (cutExitBy_meas hE hU N b) hs.aedisjoint
      (measure_ne_top _ _) (measure_ne_top _ _),
    measureReal_biUnion_finset₀ (s := Finset.range N)
      (hd'.aedisjoint.set_pairwise _) (fun i _ ↦ ha i) (fun _ _ ↦ measure_ne_top _ _)] at h
  exact h

/-- The exponential cut-set tail in Proposition 3.3 (`paper/main.tex`, lines 479–484).
The first exit occurs at jump n on E n and U n is the increase of the local
time of the cut-set by this jump. We state the inequality after multiplication
by the probability of exiting. -/
theorem prob_cut_tail_le (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Set Ω) (U : ℕ → Ω → ℝ)
    (hE : ∀ n, NullMeasurableSet (E n) P) (hU : ∀ n, AEMeasurable (U n) P)
    (hd : Pairwise (Disjoint on E)) (he : E 0 = ∅)
    (hm : ∀ᵐ ω ∂P, U 0 ω = 0 ∧ Monotone (fun n ↦ U n ω)) {c : ℝ} (hc : 0 < c)
    (hstep : ∀ (n : ℕ) (a b : ℝ), 0 ≤ a → a ≤ b →
      c * (∫ ω in {ω | ∀ m ≤ n, ω ∉ E m},
        (max a (min b (U (n+1) ω)) - max a (min b (U n ω))) ∂P) ≤
          P.real (E (n+1) ∩ {ω | a < U (n+1) ω ∧ U (n+1) ω ≤ b})) :
    ∀ t : ℝ, 0 ≤ t → P.real (⋃ n, E n ∩ {ω | t < U n ω}) ≤
      Real.exp (-(c * t)) * P.real (⋃ n, E n) := by
  intro t ht
  have hbound (N : ℕ) :
      P.real (cutExitBy E U N t) ≤ Real.exp (-(c * t)) * P.real (⋃ n, E n) := by
    let R := fun a ↦ P.real (cutExitBy E U N a)
    have hrec (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
        c * (b - a) * R b + R b ≤ R a := by
      refine le_trans (add_le_add ?_ le_rfl) (cut_exit_strip P E U hE hU hd N hab)
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left (cut_occupation_lower P E U hE hU hd hm N ha hab)
        hc.le).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun n _ ↦ hstep n a b ha hab
    refine (cut_tail_iteration hc hrec t ht).trans (mul_le_mul_of_nonneg_left
      (measureReal_mono ?_) (Real.exp_pos _).le)
    intro ω hω
    obtain ⟨n, -, hn, -⟩ := mem_iUnion₂.mp hω
    exact mem_iUnion.mpr ⟨n+1, hn⟩
  have hmono : Monotone (fun N ↦ cutExitBy E U N t) := by
    intro N M hNM ω hω
    obtain ⟨n, hn, hω'⟩ := mem_iUnion₂.mp hω
    exact mem_iUnion₂.mpr ⟨n, Finset.range_mono hNM hn, hω'⟩
  have heq : (⋃ n, E n ∩ {ω | t < U n ω}) = ⋃ N, cutExitBy E U N t := by
    ext ω
    constructor
    · intro h
      obtain ⟨n, hn⟩ := mem_iUnion.mp h
      cases n with
      | zero => simp [he] at hn
      | succ n => exact mem_iUnion.mpr ⟨n+1, mem_iUnion₂.mpr
          ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hn⟩⟩
    · intro h
      obtain ⟨N, hN⟩ := mem_iUnion.mp h
      obtain ⟨n, _, hn⟩ := mem_iUnion₂.mp hN
      exact mem_iUnion.mpr ⟨n+1, hn⟩
  rw [heq]
  exact le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top P _)).comp
    (tendsto_measure_iUnion_atTop (μ := P) hmono)) (Eventually.of_forall hbound)

end NonlinearVRJP
