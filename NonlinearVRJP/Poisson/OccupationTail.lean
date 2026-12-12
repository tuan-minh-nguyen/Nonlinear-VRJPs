/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.Occupation
import NonlinearVRJP.Poisson.ReciprocalTime
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Occupation after a fixed time

For the lower bounds in Propositions 5.5 and 5.7 (`paper/main.tex`, lines
1130–1143 and 1445–1451), we change variables from time to local time
at a vertex of infinite total local time. We first apply the occupation
formula to the absolute value on bounded intervals and then let the upper
endpoint tend to infinity. We allow either sign for the integrand.
-/

public section

open SimpleGraph Filter MeasureTheory Set Topology

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ} {c : ℝ}

local notation "S" => skeleton hG w ℓ ρ χ
local notation "L" => localTime hG w ℓ ρ χ
local notation "X" => position hG w ℓ ρ χ

variable (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e k, 0 ≤ χ e k)

include hw hc hχ

/-- If at least one vertex has infinite total local time, then the jump times
tend to infinity. -/
theorem tendsto_skeleton_time_of_eq_top (i : V) (hi : totalLocalTime hG w ℓ ρ χ i = ⊤) :
    Tendsto (fun n ↦ (S n).time) atTop atTop := by
  have hmono := monotone_skeleton_time (hG := hG) (ρ := ρ) hw hc hχ
  refine tendsto_atTop_atTop_of_monotone' hmono ?_
  rintro ⟨B, hB⟩
  refine (totalLocalTime_ne_top_iff i).mpr ⟨ℓ i + B, ?_⟩ hi
  rintro _ ⟨n, rfl⟩
  have hn : 0 ≤ (S n).time := hmono (Nat.zero_le n)
  change (S n).localTime i ≤ ℓ i + B
  rw [← localTime_skeleton_time hw hc hχ n i]
  exact (localTime_mem_Icc hw hc hχ i hn).2.trans
    (add_le_add_right (hB (mem_range_self n)) _)

variable [DecidableEq V]

private lemma tendsto_integral_occupation (i : V) (hi : totalLocalTime hG w ℓ ρ χ i = ⊤)
    {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ} (hf : ContinuousOn f (Ici c))
    (hint : IntegrableOn f (Ici c)) :
    Tendsto (fun s ↦ ∫ u in t..s, if X u = i then f (L i u) else 0) atTop
      (𝓝 (∫ v in Ioi (L i t), f v)) := by
  have htend := tendsto_skeleton_time_of_eq_top hw hc hχ i hi
  have hle (s : ℝ) (hs : 0 ≤ s) : ℓ i ≤ L i s := (localTime_mem_Icc hw hc hχ i hs).1
  have hF (s : ℝ) (hs : 0 ≤ s) : IntervalIntegrable f volume (ℓ i) (L i s) :=
    ContinuousOn.intervalIntegrable_of_Icc (hle s hs) (hf.mono fun _ h ↦ (hc i).trans h.1)
  have htail : IntegrableOn f (Ioi (L i t)) :=
    hint.mono_set fun _ h ↦ ((hc i).trans (hle t ht)).trans (le_of_lt h)
  refine (intervalIntegral_tendsto_integral_Ioi _ htail
    (tendsto_localTime_atTop_of_eq_top hw hc hχ i hi)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  rw [← intervalIntegral.integral_interval_sub_left (hF s hs) (hF t ht),
    ← intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_occupation hw hc hχ htend i hs hf)
      (intervalIntegrable_occupation hw hc hχ htend i ht hf),
    integral_occupation hw hc hχ htend i hs hf, integral_occupation hw hc hχ htend i ht hf]

/-- The time integral restricted to visits to `i` is absolutely convergent on
the whole interval after `t`. -/
theorem integrableOn_occupation_Ioi (i : V) (hi : totalLocalTime hG w ℓ ρ χ i = ⊤)
    {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ} (hf : ContinuousOn f (Ici c))
    (hint : IntegrableOn f (Ici c)) :
    IntegrableOn (fun u ↦ if X u = i then f (L i u) else 0) (Ioi t) := by
  have htend := tendsto_skeleton_time_of_eq_top hw hc hχ i hi
  refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto
    (∫ v in Ioi (L i t), ‖f v‖) t ?_ tendsto_id ?_
  · intro s
    rcases le_total s t with hs | hs
    · rw [show Ioc t (id s) = ∅ from Ioc_eq_empty_of_le hs]
      exact integrableOn_empty
    · exact ((intervalIntegrable_occupation hw hc hχ htend i ht hf).symm.trans
        (intervalIntegrable_occupation hw hc hχ htend i (ht.trans hs) hf)).1
  · refine (tendsto_integral_occupation hw hc hχ i hi ht hf.norm (Integrable.norm hint)).congr ?_
    intro s
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    split <;> simp

/-- We integrate along the visits to `i` after time `t` by integrating in the
local time variable from its current value to infinity. -/
theorem integral_occupation_Ioi (i : V) (hi : totalLocalTime hG w ℓ ρ χ i = ⊤)
    {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ} (hf : ContinuousOn f (Ici c))
    (hint : IntegrableOn f (Ici c)) :
    (∫ u in Ioi t, if X u = i then f (L i u) else 0) = ∫ v in Ioi (L i t), f v :=
  tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Ioi t (integrableOn_occupation_Ioi hw hc hχ i hi ht hf hint)
      tendsto_id)
    (tendsto_integral_occupation hw hc hχ i hi ht hf hint)

end NonlinearVRJP
