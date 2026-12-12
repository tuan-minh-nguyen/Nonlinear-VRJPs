/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.ReciprocalTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A deterministic time change for the two integral estimates

In Propositions 5.5 and 5.7 (`paper/main.tex`, lines 1148–1177 and
1493–1510) the comparison constants may depend on the path. For a
positive decreasing tail R we choose τ by R(τ(t)) = R(t+1)/(t+2).
Thus a single deterministic time change works for all the paths.
-/

public section

open Filter Topology MeasureTheory Set Asymptotics

namespace NonlinearVRJP

/-- We choose a continuous increasing time change with τ(t) ≥ t + 1
and R(τ(t)) ≤ R(t)/(t + 2) for every nonnegative t. -/
theorem exists_timeChange_of_tail {R : ℝ → ℝ} (hc : ContinuousOn R (Ici 0))
    (ha : StrictAntiOn R (Ici 0)) (hp : ∀ t, 0 ≤ t → 0 < R t)
    (hl : Tendsto R atTop (𝓝 0)) :
    ∃ τ : ℝ → ℝ, ContinuousOn τ (Ici 0) ∧ MonotoneOn τ (Ici 0) ∧
      (∀ t, 0 ≤ t → t + 1 ≤ τ t) ∧
      (∀ t, 0 ≤ t → R (τ t) ≤ R t / (t + 2)) := by
  let f := fun t ↦ R (t + 1) / (t + 2)
  have h1 (t : ℝ) (ht : 0 ≤ t) : 0 ≤ t + 1 := by positivity
  have h2 (t : ℝ) (ht : 0 ≤ t) : 0 < t + 2 := by positivity
  have hfc : ContinuousOn f (Ici 0) :=
    (hc.comp (continuousOn_id.add continuousOn_const) (fun {t} ht ↦ h1 t ht)).div
      (continuousOn_id.add continuousOn_const) (fun t ht ↦ (h2 t ht).ne')
  have hex (t : ℝ) : ∃ s, 0 ≤ t → t + 1 ≤ s ∧ R s = f t := by
    by_cases ht : 0 ≤ t
    · have hpos := hp (t + 1) (h1 t ht)
      have hft : 0 < f t := div_pos hpos (h2 t ht)
      obtain ⟨u, htu, hu⟩ := ((eventually_ge_atTop (t + 1)).and
        (hl.eventually_lt_const hft)).exists
      have hft' : f t < R (t + 1) := div_lt_self hpos (by linarith)
      obtain ⟨s, hs, he⟩ := intermediate_value_Icc' htu
        (hc.mono ((Icc_subset_Ici_iff htu).mpr (h1 t ht))) (show f t ∈ _ from ⟨hu.le, hft'.le⟩)
      exact ⟨s, fun _ ↦ ⟨hs.1, he⟩⟩
    · exact ⟨0, fun h ↦ False.elim (ht h)⟩
  let τ := fun t ↦ (hex t).choose
  have hτ (t) (ht : 0 ≤ t) : t + 1 ≤ τ t ∧ R (τ t) = f t := (hex t).choose_spec ht
  have hmem (t) (ht : 0 ≤ t) : τ t ∈ Ici 0 := (h1 t ht).trans (hτ t ht).1
  refine ⟨τ, ?_, ?_, fun t ht ↦ (hτ t ht).1, ?_⟩
  · intro t ht
    have hf : Tendsto f (𝓝[Ici 0] t) (𝓝 (R (τ t))) := by
      rw [(hτ t ht).2]
      exact hfc t ht
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro v hv
      by_cases hv0 : 0 ≤ v
      · filter_upwards [self_mem_nhdsWithin, hf.eventually_lt_const (ha hv0 (hmem t ht) hv)]
          with s hs h
        exact (ha.lt_iff_gt (hmem s hs) hv0).mp ((hτ s hs).2.trans_lt h)
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact (lt_of_not_ge hv0).trans_le (hmem s hs)
    · intro v hv
      have hv0 : 0 ≤ v := le_trans (hmem t ht) hv.le
      filter_upwards [self_mem_nhdsWithin, hf.eventually_const_lt (ha (hmem t ht) hv0 hv)]
        with s hs h
      exact (ha.lt_iff_gt hv0 (hmem s hs)).mp (h.trans_eq (hτ s hs).2.symm)
  · intro s hs t ht hst
    apply (ha.le_iff_ge (hmem t ht) (hmem s hs)).mp
    rw [(hτ t ht).2, (hτ s hs).2]
    exact div_le_div₀ (hp _ (h1 s hs)).le
      (ha.antitoneOn (h1 s hs) (h1 t ht) (add_le_add_left hst 1)) (h2 s hs)
      (add_le_add_left hst 2)
  · intro t ht
    rw [(hτ t ht).2]
    exact div_le_div_of_nonneg_right
      (ha.antitoneOn ht (h1 t ht) (lt_add_one t).le) (h2 t ht).le

/-- Given bounds for the integral over (t, ∞), we prove the estimates of
lines 1148–1177 and 1493–1510, with α(t) = √R(t). The comparison constants
can be chosen after fixing the time change. -/
theorem integral_estimates_of_timeChange {R τ F : ℝ → ℝ} (hp : ∀ t, 0 ≤ t → 0 < R t)
    (hτ : ∀ t, 0 ≤ t → t < τ t) (hR : ∀ t, 0 ≤ t → R (τ t) ≤ R t / (t + 2))
    (hF : ∃ b > 0, ∃ B > 0, ∀ᶠ t in atTop, IntegrableOn F (Ioi t) ∧
      b * R t ≤ (∫ u in Ioi t, F u) ∧ (∫ u in Ioi t, F u) ≤ B * R t) :
    let α := fun t ↦ Real.sqrt (R t)
    ((fun t ↦ α t ^ 2 - α (τ t) ^ 2) =O[atTop] (fun t ↦ ∫ u in Ioc t (τ t), F u)) ∧
    ((fun t ↦ ∫ u in Ioi t, F u) =O[atTop] (fun t ↦ α t ^ 2)) := by
  obtain ⟨b, hb, B, hB, h⟩ := hF
  have hd : Tendsto τ atTop atTop := tendsto_atTop_mono' _
    ((eventually_ge_atTop 0).mono (fun t ht ↦ (hτ t ht).le)) tendsto_id
  have hsmall : Tendsto (fun t : ℝ ↦ B / (t + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 2 tendsto_id)
  dsimp only
  constructor
  · refine IsBigO.of_bound (2 / b) ?_
    filter_upwards [eventually_ge_atTop 0, h, hd.eventually h,
      hsmall.eventually_lt_const (half_pos hb)] with t ht hf hf' hsmall'
    have ht' := ht.trans (hτ t ht).le
    have hr := hp t ht
    have hr' := hp (τ t) ht'
    have hupper : (∫ u in Ioi (τ t), F u) ≤ b / 2 * R t := calc
      _ ≤ B * (R t / (t + 2)) :=
        hf'.2.2.trans (mul_le_mul_of_nonneg_left (hR t ht) hB.le)
      _ = B / (t + 2) * R t := by rw [← mul_div_assoc, mul_div_right_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall'.le hr.le
    have hlow : b / 2 * R t ≤ ∫ u in Ioc t (τ t), F u := by
      rw [← intervalIntegral.integral_of_le (hτ t ht).le,
        ← intervalIntegral.integral_Ioi_sub_Ioi hf.1 (hτ t ht).le]
      exact le_trans (by linarith : b / 2 * R t ≤ b * R t - b / 2 * R t)
        (sub_le_sub hf.2.1 hupper)
    have hlt : R (τ t) ≤ R t := (hR t ht).trans (div_lt_self hr (by linarith)).le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.sq_sqrt hr.le, Real.sq_sqrt hr'.le,
      abs_of_nonneg (sub_nonneg.mpr hlt)]
    calc
      _ ≤ R t := sub_le_self _ hr'.le
      _ = 2 / b * (b / 2 * R t) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlow.trans (le_abs_self _)) (by positivity)
  · refine IsBigO.of_bound B ?_
    filter_upwards [eventually_ge_atTop 0, h] with t ht hf
    have hr := hp t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.sq_sqrt hr.le, abs_of_pos hr,
      abs_of_nonneg ((mul_pos hb hr).le.trans hf.2.1)]
    exact hf.2.2

/-- One deterministic function suffices for both powers of the weight.
We take the maximum of the two time changes. -/
theorem exists_timeChange_reciprocalTail {w : ℝ → ℝ} {a c : ℝ}
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c))
    (hC : ContinuousOn w (Ici c)) (hint : IntegrableOn (fun u ↦ (w u)⁻¹) (Ici c))
    (ha : c ≤ a) :
    ∃ τ : ℝ → ℝ, ContinuousOn τ (Ici 0) ∧ MonotoneOn τ (Ici 0) ∧
      (∀ t, 0 ≤ t → t < τ t) ∧
      (∀ t, 0 ≤ t → Tendsto (fun n : ℕ ↦ τ^[n] t) atTop atTop) ∧
      (∀ p : ℕ, p = 2 ∨ p = 3 → ∀ t, 0 ≤ t →
        reciprocalTail w p (τ t + a) ≤ reciprocalTail w p (t + a) / (t + 2)) := by
  let R := fun p t ↦ reciprocalTail w p (t + a)
  have hs (t) (ht : 0 ≤ t) : c ≤ t + a := ha.trans (le_add_of_nonneg_left ht)
  have hr (p : ℕ) (hp : 1 ≤ p) :
      ∃ σ : ℝ → ℝ, ContinuousOn σ (Ici 0) ∧ MonotoneOn σ (Ici 0) ∧
        (∀ t, 0 ≤ t → t + 1 ≤ σ t) ∧ (∀ t, 0 ≤ t → R p (σ t) ≤ R p t / (t + 2)) :=
    exists_timeChange_of_tail
      ((continuousOn_reciprocalTail hw hm hC hint hp).comp
        (continuousOn_id.add continuousOn_const) fun {t} ht ↦ hs t ht)
      ((strictAntiOn_reciprocalTail hw hm hC hint hp).comp_strictMonoOn
        (strictMonoOn_id.add_const a) fun {t} ht ↦ hs t ht)
      (fun t ht ↦ reciprocalTail_pos hw hm hC hint hp (hs t ht))
      ((tendsto_reciprocalTail w p).comp (tendsto_atTop_add_const_right atTop a tendsto_id))
  obtain ⟨σ, hcσ, hmσ, hlσ, hbσ⟩ := hr 2 (by decide)
  obtain ⟨υ, hcυ, hmυ, hlυ, hbυ⟩ := hr 3 (by decide)
  let τ := fun t ↦ max (σ t) (υ t)
  have hτ (t) (ht : 0 ≤ t) : t + 1 ≤ τ t := (hlσ t ht).trans (le_max_left _ _)
  refine ⟨τ, hcσ.sup hcυ, hmσ.max hmυ, fun t ht ↦ (lt_add_one t).trans_le (hτ t ht), ?_, ?_⟩
  · intro t ht
    refine tendsto_atTop_mono (f := fun n : ℕ ↦ (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    induction n with
    | zero => simpa using ht
    | succ n ih =>
      rw [Function.iterate_succ_apply', Nat.cast_succ]
      exact (add_le_add_left ih 1).trans (hτ _ ((Nat.cast_nonneg n).trans ih))
  · intro p hp t ht
    have ht' := ht.trans (lt_add_one t).le
    have hle := (strictAntiOn_reciprocalTail hw hm hC hint
      (show 1 ≤ p by rcases hp with rfl | rfl <;> decide)).antitoneOn
    rcases hp with rfl | rfl
    · exact (hle (hs _ (ht'.trans (hlσ t ht))) (hs _ (ht'.trans (hτ t ht)))
        (add_le_add_left (le_max_left _ _) a)).trans (hbσ t ht)
    · exact (hle (hs _ (ht'.trans (hlυ t ht))) (hs _ (ht'.trans (hτ t ht)))
        (add_le_add_left (le_max_right _ _) a)).trans (hbυ t ht)

end NonlinearVRJP
