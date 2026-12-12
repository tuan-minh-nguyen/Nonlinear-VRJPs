/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.ClockStrongLaw
import NonlinearVRJP.Localisation.TrapSum
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi

/-!
# Clock events for confinement to the centre and its neighbours

For Proposition 3.2 (`paper/main.tex`, lines 393–468), we impose separate conditions
on each directed edge. We require a lower bound on the clock sums for jumps from
the centre, an upper bound on a weighted sum for jumps back, and a lower bound on
the first clock for every other jump from a neighbour.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace NonlinearVRJP

/-- For an edge leaving the centre, the first `m + 1` clocks sum to at least `m / 2 + K`. -/
def trapOut (K : ℕ) : Set (ℕ → ℝ) :=
  {x | ∀ m : ℕ, (m : ℝ) / 2 + K ≤ ∑ k ∈ range (m + 1), x k}

/-- For an edge returning to the centre, we bound the accumulated holding time
at the neighbour by one. Here `c` bounds the initial local times from below,
and `M` bounds the initial local times within distance two from above. -/
def trapBack (w : ℝ → ℝ) (c M : ℝ) (K : ℕ) : Set (ℕ → ℝ) :=
  {x | ∀ m : ℕ, (∑ k ∈ range m, x k / w (c + ((k : ℝ) / 2 + K) / w (M + 1))) ≤ 1}

/-- On every other edge leaving a neighbour, the first clock exceeds `w (M + 1)`. -/
def trapAway (w : ℝ → ℝ) (M : ℝ) : Set (ℕ → ℝ) :=
  {x | w (M + 1) < x 0}

theorem measurableSet_trapOut (K : ℕ) : MeasurableSet (trapOut K) := by
  simp only [trapOut, Set.ofPred_forall]
  refine MeasurableSet.iInter fun m ↦ measurableSet_le measurable_const ?_
  exact measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i

theorem measurableSet_trapBack (w : ℝ → ℝ) (c M : ℝ) (K : ℕ) :
    MeasurableSet (trapBack w c M K) := by
  simp only [trapBack, Set.ofPred_forall]
  refine MeasurableSet.iInter fun m ↦ measurableSet_le ?_ measurable_const
  exact measurable_fun_sum _ fun i _ ↦ (measurable_pi_apply i).div_const _

theorem measurableSet_trapAway (w : ℝ → ℝ) (M : ℝ) : MeasurableSet (trapAway w M) :=
  measurableSet_lt measurable_const (measurable_pi_apply 0)

private lemma exp_large {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hl : HasLaw X (expMeasure 1) P) (t : ℝ) (ht : 0 ≤ t) :
    0 < P.real {ω | t < X ω} := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [hl.measureReal_eq (p := fun x ↦ t < x) measurableSet_Ioi]
  change 0 < (expMeasure 1).real (Set.Ioi t)
  rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
    ← cdf_eq_real, cdf_expMeasure_eq zero_lt_one, ite_eq_left ht, sub_sub_cancel]
  exact Real.exp_pos _

private lemma exp_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hl : ∀ k, HasLaw (X k) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, ∀ k, 0 ≤ X k ω := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  refine ae_all_iff.mpr fun k ↦ ?_
  suffices ∀ᵐ ω ∂P, 0 < X k ω from this.mono fun _ h ↦ h.le
  rw [ae_iff]
  simp only [not_lt]
  rw [(hl k).measure_eq (p := fun x ↦ x ≤ 0) measurableSet_Iic]
  change expMeasure 1 (Set.Iic 0) = 0
  rw [← ofReal_cdf, cdf_expMeasure_eq zero_lt_one]
  simp

private lemma exists_pos_tail_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hl : ∀ k, HasLaw (X k) (expMeasure 1) P) :
    ∃ N : ℕ, 0 < P {ω | ∀ m : ℕ, (m : ℝ) / 2 ≤ (∑ k ∈ range m, X k ω) + N} := by
  have hmean : ∫ ω, X 0 ω ∂P = 1 := (hl 0).integral_eq.trans integral_id_expMeasure_one
  have hs := strong_law_ae_real X (integrable_of_integral_eq_one hmean)
    (fun _ _ hne ↦ hind.indepFun hne) (fun i ↦ (hl i).identDistrib (hl 0))
  rw [hmean] at hs
  by_contra! h
  have hbad : ∀ᵐ ω ∂P, ∀ N : ℕ, ¬ ∀ m : ℕ, (m : ℝ) / 2 ≤ (∑ k ∈ range m, X k ω) + N := by
    refine ae_all_iff.mpr fun N ↦ ?_
    rw [ae_iff]
    simp only [not_not]
    exact le_antisymm (h N) bot_le
  obtain ⟨ω, hω, hn, hbadω⟩ := (hs.and ((exp_nonneg hl).and hbad)).exists
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hω).1 (1 / 2) (by norm_num))
  refine hbadω N fun m ↦ ?_
  by_cases hm : m ≤ N
  · refine le_trans ?_ (le_add_of_nonneg_left (sum_nonneg fun k _ ↦ hn k))
    exact (half_le_self (Nat.cast_nonneg m)).trans (Nat.cast_le.mpr hm)
  · have hp : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_le N |>.trans_lt (lt_of_not_ge hm))
    have hx := (lt_div_iff₀ hp).mp (hN m (le_of_not_ge hm))
    linarith only [hx, Nat.cast_nonneg (α := ℝ) N]

private lemma trapOut_pos {P : Measure (ℕ → ℝ)} [IsProbabilityMeasure P]
    (hind : iIndepFun (fun k (x : ℕ → ℝ) ↦ x k) P)
    (hl : ∀ k, HasLaw (fun x : ℕ → ℝ ↦ x k) (expMeasure 1) P) (K : ℕ) :
    0 < P.real (trapOut K) := by
  let Y := fun k (x : ℕ → ℝ) ↦ x (k+1)
  have ht : iIndepFun Y P := hind.precomp (g := Nat.succ) Nat.succ_injective
  obtain ⟨N, hN⟩ := exists_pos_tail_bound ht (fun k ↦ hl (k+1))
  let A : Set (ℕ → ℝ) := {x | ∀ m : ℕ, (m : ℝ) / 2 ≤ (∑ k ∈ range m, x k) + N}
  have hA : MeasurableSet A := by
    simp only [A, Set.ofPred_forall]
    refine MeasurableSet.iInter fun m ↦ measurableSet_le measurable_const ?_
    exact (measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i).add_const _
  let X (x : ℕ → ℝ) := x 0
  let Z := fun (x : ℕ → ℝ) k ↦ x (k+1)
  have hXZ : IndepFun X Z P := by
    let i : ({0} : Set ℕ) := ⟨0, rfl⟩
    let j (k : ℕ) : Set.Ioi (0 : ℕ) := ⟨k+1, Nat.succ_pos _⟩
    have hh := hind.indepFun_set {0} (Set.Ioi 0) (by simp) (fun k ↦ measurable_pi_apply k)
    exact hh.comp (measurable_pi_apply i) (Measurable.of_eval fun k ↦ measurable_pi_apply (j k))
  let b : ℝ := K + (N : ℝ)
  have hb : 0 < P.real (X ⁻¹' Set.Ioi b) := exp_large (hl 0) b (by unfold b; positivity)
  have hn : 0 < P.real (Z ⁻¹' A) :=
    ENNReal.toReal_pos hN.ne' (measure_ne_top P _)
  have heq : P.real (X ⁻¹' Set.Ioi b ∩ Z ⁻¹' A) =
      P.real (X ⁻¹' Set.Ioi b) * P.real (Z ⁻¹' A) := by
    rw [measureReal_def, hXZ.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi hA,
      ENNReal.toReal_mul]
    rfl
  refine lt_of_lt_of_le (mul_pos hb hn) ?_
  rw [← heq]
  refine measureReal_mono ?_
  rintro x ⟨hx, hz⟩ m
  change (K : ℝ) + N < x 0 at hx
  have hy : (m : ℝ) / 2 ≤ (∑ k ∈ range m, x (k+1)) + N := hz m
  rw [sum_range_succ']
  linarith only [hy, hx]

private lemma trapBack_half {P : Measure (ℕ → ℝ)} [IsProbabilityMeasure P]
    (hl : ∀ k, HasLaw (fun x : ℕ → ℝ ↦ x k) (expMeasure 1) P)
    {w : ℝ → ℝ} {c M : ℝ} (hw : ∀ t, c ≤ t → 0 < w t) (hD : 0 < w (M + 1))
    {K : ℕ} (hK : ∀ m : ℕ, (∑ k ∈ range m, (w (c + ((k : ℝ) / 2 + K) / w (M + 1)))⁻¹) ≤ 1 / 2) :
    1 / 2 ≤ P.real (trapBack w c M K) := by
  let d (k : ℕ) := w (c + ((k : ℝ) / 2 + K) / w (M + 1))
  let S (n : ℕ) (x : ℕ → ℝ) := ∑ k ∈ range n, x k / d k
  let B (n : ℕ) := {x | ∃ m ≤ n, 1 < S m x}
  have hd (k : ℕ) : 0 < d k := hw _ (le_add_of_nonneg_right (by positivity))
  have hmean (k : ℕ) : ∫ x, x k ∂P = 1 := (hl k).integral_eq.trans integral_id_expMeasure_one
  have hint (k : ℕ) : Integrable (fun x ↦ x k / d k) P :=
    (integrable_of_integral_eq_one (hmean k)).div_const _
  have hmon : Monotone B := by
    rintro n m hnm x ⟨k, hk, hx⟩
    exact ⟨k, hk.trans hnm, hx⟩
  have hb (n : ℕ) : P.real (B n) ≤ 1 / 2 := by
    have hpos : 0 ≤ᵐ[P] S n := by
      filter_upwards [exp_nonneg hl] with x hx
      exact sum_nonneg fun k _ ↦ div_nonneg (hx k) (hd k).le
    have hintS : Integrable (S n) P := integrable_finsetSum _ fun k _ ↦ hint k
    have hmark := mul_meas_ge_le_integral_of_nonneg hpos hintS 1
    rw [one_mul] at hmark
    refine le_trans ?_ (hmark.trans ?_)
    · refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
      filter_upwards [exp_nonneg hl] with x hx
      rintro ⟨m, hm, hmx⟩
      exact hmx.le.trans (sum_le_sum_of_subset_of_nonneg (range_mono hm)
        fun k _ _ ↦ div_nonneg (hx k) (hd k).le)
    · unfold S
      rw [integral_finsetSum _ fun k _ ↦ hint k]
      simp only [integral_div, hmean, one_div]
      simpa only [one_div, d] using hK n
  have ht : Tendsto (fun n ↦ P.real (B n)) atTop (𝓝 (P.real (⋃ n, B n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top P _)).comp (tendsto_measure_iUnion_atTop hmon)
  have hc : P.real (trapBack w c M K)ᶜ ≤ 1 / 2 := by
    refine (measureReal_mono ?_).trans (le_of_tendsto' ht hb)
    intro x hx
    change ¬ ∀ m, S m x ≤ 1 at hx
    obtain ⟨m, hm⟩ := not_forall.mp hx
    exact Set.mem_iUnion.mpr ⟨m, m, le_rfl, lt_of_not_ge hm⟩
  rw [probReal_compl_eq_one_sub (measurableSet_trapBack w c M K)] at hc
  linarith only [hc]

/-- A single threshold and probability bound suffice for all three types of edge,
independently of the graph and of the probability space carrying the clocks. -/
theorem exists_trap_probability {w : ℝ → ℝ} {c M : ℝ} (hw : ∀ t, c ≤ t → 0 < w t)
    (hm : MonotoneOn w (Set.Ici c)) (hint : IntegrableOn (fun t ↦ (w t)⁻¹) (Set.Ici c))
    (hM : c ≤ M) :
    ∃ K : ℕ, ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (χ : ℕ → Ω → ℝ),
      iIndepFun χ P → (∀ k, HasLaw (χ k) (expMeasure 1) P) →
      p ≤ P.real ((fun ω k ↦ χ k ω) ⁻¹' trapOut K) ∧
      p ≤ P.real ((fun ω k ↦ χ k ω) ⁻¹' trapBack w c M K) ∧
      p ≤ P.real ((fun ω k ↦ χ k ω) ⁻¹' trapAway w M) := by
  have hD : 0 < w (M + 1) := hw _ (hM.trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨K, hK⟩ := (tendsto_trap_sum hw hm hint hD (1 / 2) (by norm_num)).exists
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let μ := Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)
  have hi : iIndepFun (fun k (x : ℕ → ℝ) ↦ x k) μ :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hl (k : ℕ) : HasLaw (fun x : ℕ → ℝ ↦ x k) (expMeasure 1) μ :=
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval (fun _ ↦ expMeasure 1) k⟩
  have ho := trapOut_pos hi hl K
  have hb := trapBack_half hl hw hD hK
  have ha : 0 < μ.real (trapAway w M) := exp_large (hl 0) _ hD.le
  let p := min (μ.real (trapOut K)) (min (1 / 2) (μ.real (trapAway w M)))
  have hp : 0 < p := lt_min ho (lt_min (by norm_num) ha)
  have hp1 : p ≤ μ.real (trapOut K) := min_le_left _ _
  have hp2 : p ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hp3 : p ≤ μ.real (trapAway w M) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨K, p, hp, hp1.trans measureReal_le_one, ?_⟩
  intro Ω _ P _ χ hind hlaw
  have hχ : HasLaw (fun ω k ↦ χ k ω) μ P :=
    hind.hasLaw_infinitePi hlaw (aemeasurable_pi_iff.mpr fun k ↦ (hlaw k).aemeasurable)
  have he (A : Set (ℕ → ℝ)) (hA : MeasurableSet A) :
      P.real ((fun ω k ↦ χ k ω) ⁻¹' A) = μ.real A :=
    hχ.measureReal_eq (p := fun x ↦ x ∈ A) hA
  rw [he _ (measurableSet_trapOut K), he _ (measurableSet_trapBack w c M K),
    he _ (measurableSet_trapAway w M)]
  exact ⟨hp1, hp2.trans hb, hp3⟩

end NonlinearVRJP
