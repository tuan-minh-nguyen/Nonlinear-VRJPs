/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.NextJump

/-!
# The next jump in a prescribed interval

For Proposition 2.1 (`paper/main.tex`, lines 295–299), we test the
conditional distribution of the next jump against any event of the
history at jump n. On the event that jump n has occurred by time t, we
separate survival up to t from the probability of jumping to a specified
neighbour in the following interval of length h.
-/

public section

open SimpleGraph Set MeasureTheory ProbabilityTheory Filter

namespace NonlinearVRJP

/-- We factor the mass of (x,x+h] into the survival probability at x
and the mass of (0,h]. -/
theorem expMeasure_Ioc_add {R x h : ℝ} (hR : 0 < R) (hx : 0 ≤ x) (hh : 0 ≤ h) :
    expMeasure R (Ioc x (x+h)) =
      ENNReal.ofReal (1 - Real.exp (-R * h)) * ENNReal.ofReal (Real.exp (-R * x)) := by
  have : IsProbabilityMeasure (expMeasure R) := isProbabilityMeasure_expMeasure hR
  have he : Ioc x (x+h) = Iic (x+h) \ Iic x := by
    ext u
    simp only [mem_Ioc, Set.mem_sdiff, mem_Iic, not_le, and_comm]
  have hpos : 0 ≤ 1 - Real.exp (-R * h) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR.le) hh))
  rw [he, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  change (expMeasure R).real _ = _
  rw [measureReal_sdiff (Iic_subset_Iic.mpr (le_add_of_nonneg_right hh)) measurableSet_Iic,
    ← cdf_eq_real, ← cdf_eq_real, cdf_expMeasure_eq hR, cdf_expMeasure_eq hR,
    ite_eq_left (add_nonneg hx hh), ite_eq_left hx, mul_add, neg_add, Real.exp_add,
    neg_mul, neg_mul]
  ring

variable {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Nontrivial V] [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [G.LocallyFinite] {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t)
  (hm : MonotoneOn w (Ici c))
  (hwm : Measurable (fun t ↦ w (max c t))) (hc : ∀ v, c ≤ ℓ v)
  (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "S" => (fun ω ↦ skeleton g w ℓ ρ (fun e k ↦ χ e k ω))
local notation "H" => (fun ω ↦ jumpHistory g w ℓ ρ (fun e k ↦ χ e k ω))

include hw hc hind hlaw

include hwm in
open Classical in
/-- Joint probability of a history event, survival through t and a
jump to j at the next jump time in (t,t+h]. -/
theorem measure_jump_interval_of_measurable (n : ℕ) (v : V) (j : G.neighborSet v)
    {A : Set (Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ))} (hA : MeasurableSet A)
    (t : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    P {ω | (S ω n).pos = v ∧ H ω n ∈ A ∧ (S ω n).time ≤ t ∧ t < (S ω (n+1)).time ∧
      (S ω (n+1)).time ≤ t+h ∧ (S ω (n+1)).pos = j.val} =
    ∫⁻ ω, if (S ω n).pos = v ∧ H ω n ∈ A ∧ (S ω n).time ≤ t then
      let r := fun i : G.neighborSet v ↦ w ((S ω n).localTime i)
      let R := ∑ i, r i
      ENNReal.ofReal (r j / R * (1 - Real.exp (-R*h))) *
        ENNReal.ofReal (Real.exp (-R * (t - (S ω n).time)))
      else 0 ∂P := by
  let Hist := Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ)
  let τ := fun z : Hist ↦ (z (Fin.last n)).1
  let B := {p : Hist × ℝ | p.1 ∈ A ∧ τ p.1 ≤ t ∧ t - τ p.1 < p.2 ∧ p.2 ≤ t - τ p.1 + h}
  have hτ₀ : Measurable τ := (measurable_pi_apply (Fin.last n)).fst
  have hτ : Measurable (fun p : Hist × ℝ ↦ τ p.1) :=
    hτ₀.comp measurable_fst
  have hB : MeasurableSet B :=
    (measurable_fst hA).inter ((measurableSet_le hτ measurable_const).inter
      ((measurableSet_lt (measurable_const.sub hτ) measurable_snd).inter
        (measurableSet_le measurable_snd ((measurable_const.sub hτ).add_const _))))
  have he (ω : Ω) (u : ℝ) : (H ω n, u) ∈ B ↔ H ω n ∈ A ∧ (S ω n).time ≤ t ∧
      t - (S ω n).time < u ∧ u ≤ t - (S ω n).time + h := Iff.rfl
  refine (congrArg P ?_).trans ((measure_next_jump_of_measurable hconn hw hwm hc ρ χ hind hlaw n v j hB).trans
    (lintegral_congr_ae ?_))
  · ext ω
    simp only [mem_ofPred_eq, he, sub_lt_sub_iff_right, sub_add_eq_add_sub,
      sub_le_sub_iff_right]
    tauto
  filter_upwards [ae_clock_regular hconn P χ hind hlaw] with ω hω
  let r := fun i : G.neighborSet v ↦ w ((S ω n).localTime i)
  have hr (i) : 0 < r i :=
    hw _ ((hc i).trans ((admissible_skeleton (hG := g) (ρ := ρ) hw hc hω.1 n).2 i))
  have : Nonempty (G.neighborSet v) := (g v).to_subtype
  have hR : 0 < ∑ i, r i := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
  by_cases hv : (S ω n).pos = v
  · by_cases h₁ : H ω n ∈ A ∧ (S ω n).time ≤ t
    · have hb : {u | (H ω n, u) ∈ B} = Ioc (t - (S ω n).time) (t - (S ω n).time + h) := by
        ext u
        simp only [mem_ofPred_eq, he, h₁.1, h₁.2, true_and, mem_Ioc]
      simp only [ite_eq_left hv, ite_eq_left (And.intro hv h₁), hb]
      rw [expMeasure_Ioc_add hR (sub_nonneg.mpr h₁.2) hh,
        ENNReal.ofReal_mul (div_pos (hr j) hR).le, mul_assoc]
    · have hb : {u | (H ω n, u) ∈ B} = ∅ := by
        ext u
        simp only [mem_ofPred_eq, he, notMem_empty, iff_false]
        exact fun h' ↦ h₁ ⟨h'.1, h'.2.1⟩
      simp [hv, h₁, hb]
  simp [hv]

include hm in
open Classical in
/-- Next jump in a prescribed interval for nondecreasing reinforcement. -/
theorem measure_jump_interval (n : ℕ) (v : V) (j : G.neighborSet v)
    {A : Set (Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ))} (hA : MeasurableSet A)
    (t : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    P {ω | (S ω n).pos = v ∧ H ω n ∈ A ∧ (S ω n).time ≤ t ∧ t < (S ω (n+1)).time ∧
      (S ω (n+1)).time ≤ t+h ∧ (S ω (n+1)).pos = j.val} =
    ∫⁻ ω, if (S ω n).pos = v ∧ H ω n ∈ A ∧ (S ω n).time ≤ t then
      let r := fun i : G.neighborSet v ↦ w ((S ω n).localTime i)
      let R := ∑ i, r i
      ENNReal.ofReal (r j / R * (1 - Real.exp (-R*h))) *
        ENNReal.ofReal (Real.exp (-R * (t - (S ω n).time)))
      else 0 ∂P :=
  measure_jump_interval_of_measurable hconn hw (measurable_weight_max_of_monotoneOn hm) hc
    ρ χ hind hlaw n v j hA t hh

end NonlinearVRJP
