/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.RaceFirstJump
import NonlinearVRJP.Construction.ClockLaw

/-!
# Two jumps in a short interval

At the initial time in Proposition 2.1 (`paper/main.tex`, lines 295–310),
the first two jumps use distinct directed edges even when the second
jump returns to the starting vertex. We estimate their probability by
bounding the first two exponential clocks separately.
-/

public section

open MeasureTheory ProbabilityTheory Set SimpleGraph Filter Topology

namespace NonlinearVRJP

variable {V Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : SimpleGraph V} [G.LocallyFinite] {hG : ∀ v, (G.neighborSet v).Nonempty}
  {w : ℝ → ℝ} {ℓ : V → ℝ} {ρ : V} {c : ℝ} (hw : ∀ t, c ≤ t → 0 < w t)
  (hm : MonotoneOn w (Ici c)) (hc : ∀ v, c ≤ ℓ v)

omit [IsProbabilityMeasure P] in
private lemma measureReal_expClock_le {E : Ω → ℝ} (hl : HasLaw E (expMeasure 1) P)
    {u : ℝ} (hu : 0 ≤ u) : P.real (E ⁻¹' Iic u) ≤ u := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  change P.real {ω | E ω ≤ u} ≤ u
  rw [hl.measureReal_eq (p := fun y ↦ y ≤ u) measurableSet_Iic]
  change (expMeasure 1).real (Iic u) ≤ u
  rw [← cdf_eq_real, cdf_expMeasure_eq zero_lt_one, ite_eq_left hu, one_mul]
  linarith only [Real.add_one_le_exp (-u)]

include hw hm hc

private lemma two_jumps_clocks {χ : G.Dart → ℕ → ℝ} (hχ : ∀ e n, 0 ≤ χ e n)
    (j : G.neighborSet ρ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hj : (skeleton hG w ℓ ρ χ 1).pos = j)
    (h1 : (skeleton hG w ℓ ρ χ 1).time ≤ t)
    (h2 : (skeleton hG w ℓ ρ χ 2).time ≤ t) :
    ∃ k : G.neighborSet j, χ ⟨(ρ, j), j.2⟩ 0 ≤ t * w (ℓ j) ∧
      χ ⟨(j, k), k.2⟩ 0 ≤ t * w (ℓ k + 1) := by
  classical
  let S := skeleton hG w ℓ ρ χ
  have hx : (S 1).pos = j := hj
  have hd : 0 ≤ (S 1).time := by
    rw [show (S 1).time = 0 + holding hG w ℓ ρ χ 0 from rfl, zero_add]
    exact holding_nonneg hw hc hχ 0
  have hfirst : χ ⟨(ρ, j), j.2⟩ 0 ≤ t * w (ℓ j) := by
    let J : G.neighborSet ρ := (S 0).next hG w
    have hJ : J = j := Subtype.ext hx
    rw [skeleton_succ_time, skeleton_zero_time, zero_add] at h1
    change χ ⟨(ρ, J), J.2⟩ 0 / w (ℓ J) ≤ t at h1
    rw [hJ] at h1
    exact (div_le_iff₀ (hw _ (hc j))).mp h1
  let K := (S 1).next hG w
  let e : G.Dart := ⟨((S 1).pos, K), K.property⟩
  have hne : e.fst ≠ (S 0).pos := by
    change (S 1).pos ≠ ρ
    rw [hx]
    exact j.property.ne'
  have hres : (S 1).residual e = χ e 0 := by
    change ((S 0).step hG w χ).residual e = _
    simp only [SkeletonState.step, ite_eq_right hne]
    rfl
  have hL : (S 1).localTime K ≤ ℓ K + 1 := by
    have hu := h1.trans ht1
    rw [skeleton_succ_time, skeleton_zero_time, zero_add] at hu
    change (skeleton hG w ℓ ρ χ (0+1)).localTime K ≤ _
    rw [skeleton_succ_localTime, skeleton_zero_localTime]
    by_cases h : K.val = (S 0).pos
    · rw [h, Function.update_self]
      exact add_le_add_right hu _
    · rw [Function.update_of_ne h]
      exact le_add_of_nonneg_right zero_le_one
  have hlow : c ≤ (S 1).localTime K :=
    (hc _).trans ((admissible_skeleton (hG := hG) (ρ := ρ) hw hc hχ 1).2 _)
  have hhold : holding hG w ℓ ρ χ 1 ≤ t := by
    rw [skeleton_succ_time] at h2
    exact (le_add_of_nonneg_left hd).trans h2
  change (S 1).residual e / w ((S 1).localTime K) ≤ t at hhold
  rw [hres] at hhold
  have he := ((div_le_iff₀ (hw _ hlow)).mp hhold).trans
    (mul_le_mul_of_nonneg_left (hm hlow (hlow.trans hL) hL) ht)
  let k : G.neighborSet j := ⟨K, by rw [← hx]; exact K.property⟩
  have heq : (⟨(j, k), k.property⟩ : G.Dart) = e := by
    apply Dart.toProd_injective
    exact Prod.ext hx.symm rfl
  exact ⟨k, hfirst, by rw [heq]; exact he⟩

variable (hG : ∀ v, (G.neighborSet v).Nonempty) (ρ : V)
  (hconn : G.Connected) {χ : G.Dart → ℕ → Ω → ℝ}
  (hind : iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P)
  (hl : ∀ e n, HasLaw (χ e n) (expMeasure 1) P)

local notation "S" => (fun ω ↦ skeleton hG w ℓ ρ (fun e n ↦ χ e n ω))

include hconn hind hl

/-- Quadratic bound for two or more jumps with a prescribed first destination. -/
theorem prob_two_jumps_le (j : G.neighborSet ρ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    P.real {ω | (S ω 1).pos = j ∧ (S ω 1).time ≤ t ∧ (S ω 2).time ≤ t} ≤
      t ^ 2 * (w (ℓ j) * ∑ k : G.neighborSet j, w (ℓ k + 1)) := by
  let e : G.Dart := ⟨(ρ, j), j.property⟩
  let f : G.neighborSet j → G.Dart := fun k ↦ ⟨(j, k), k.property⟩
  let A := χ e 0 ⁻¹' Iic (t * w (ℓ j))
  let B := fun k : G.neighborSet j ↦ χ (f k) 0 ⁻¹' Iic (t * w (ℓ k + 1))
  calc
    _ ≤ P.real (⋃ k, A ∩ B k) := by
      refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
      filter_upwards [ae_clock_regular hconn P χ hind hl] with ω hω
      rintro ⟨hj, h1, h2⟩
      exact mem_iUnion.mpr (two_jumps_clocks hw hm hc hω.1 j ht ht1 hj h1 h2)
    _ ≤ ∑ k, P.real (A ∩ B k) := measureReal_iUnion_fintype_le _
    _ ≤ _ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hne : (e, (0 : ℕ)) ≠ (f k, 0) := by
        intro h
        exact j.property.ne (congrArg (fun q : G.Dart × ℕ ↦ q.1.fst) h)
      have hi : IndepFun (χ e 0) (χ (f k) 0) P := hind.indepFun hne
      have hAB : P.real (A ∩ B k) = P.real A * P.real (B k) := by
        unfold A B
        rw [measureReal_def, hi.measure_inter_preimage_eq_mul _ _
          measurableSet_Iic measurableSet_Iic, ENNReal.toReal_mul]
        rfl
      rw [hAB]
      have hA := mul_nonneg ht (hw _ (hc j)).le
      have hB := mul_nonneg ht (hw _ ((hc k).trans (le_add_of_nonneg_right zero_le_one))).le
      refine (mul_le_mul (measureReal_expClock_le (hl e 0) hA)
        (measureReal_expClock_le (hl (f k) 0) hB) measureReal_nonneg hA).trans_eq ?_
      ring

/-- The infinitesimal transition rate for exactly one jump, at the initial
time of the construction. -/
theorem tendsto_exactly_one_jump_rate (j : G.neighborSet ρ) :
    Tendsto (fun t ↦ P.real {ω | (S ω 1).pos = j ∧ (S ω 1).time ≤ t ∧ t < (S ω 2).time} / t)
      (𝓝[>] 0) (𝓝 (w (ℓ j))) := by
  let C := w (ℓ j) * ∑ k : G.neighborSet j, w (ℓ k + 1)
  let A := fun t ↦ {ω | (S ω 1).pos = j ∧ (S ω 1).time ≤ t}
  let B := fun t ↦ {ω | (S ω 1).pos = j ∧ (S ω 1).time ≤ t ∧ t < (S ω 2).time}
  let D := fun t ↦ {ω | (S ω 1).pos = j ∧ (S ω 1).time ≤ t ∧ (S ω 2).time ≤ t}
  have hu : Tendsto (fun t ↦ P.real (A t) / t) (𝓝[>] 0) (𝓝 (w (ℓ j))) :=
    tendsto_first_jump_rate hG ρ (fun v ↦ hw _ (hc v)) hind hl j
  have hz : Tendsto (fun t : ℝ ↦ t * C) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, id_eq] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
        (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0))).mul_const C
  have hlower := hu.sub hz
  rw [sub_zero] at hlower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hu ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with t ht ht1
    change 0 < t at ht
    change t < 1 at ht1
    have hinc : A t ⊆ B t ∪ D t := by
      rintro ω ⟨hj, h1⟩
      rcases lt_or_ge t (S ω 2).time with h | h
      · exact Or.inl ⟨hj, h1, h⟩
      · exact Or.inr ⟨hj, h1, h⟩
    have hD : P.real (D t) ≤ t ^ 2 * C :=
      prob_two_jumps_le hw hm hc hG ρ hconn hind hl j ht.le ht1.le
    have hb := (measureReal_mono (μ := P) hinc).trans
      ((measureReal_union_le _ _).trans (add_le_add_right hD _))
    change P.real (A t) / t - t * C ≤ P.real (B t) / t
    rw [sub_le_iff_le_add, div_le_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
    exact hb.trans_eq (by ring)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    exact div_le_div_of_nonneg_right
      (measureReal_mono (show B t ⊆ A t from fun _ h ↦ ⟨h.1, h.2.1⟩)) ht.le

end NonlinearVRJP
