/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.PartitionRatio
public import NonlinearVRJP.Construction.LocalTime
public import Mathlib.Order.LiminfLimsup

/-!
# Comparison between jump times

For Proposition 5.11 (paper/main.tex, lines 1808–1812 and 2063–2111), we
extend a comparison at jump times to all sufficiently large real times.
For two distinct vertices, at most one of their local times increases on
each holding interval. We also compare the sums over two nonempty subsets
which may vary with time.
-/

public section

open SimpleGraph Filter Finset

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ} {c : ℝ} {I : Set V}
  (hw : ∀ r, c ≤ r → 0 < w r) (hc : ∀ v, c ≤ ℓ v)
  (hpos : ∀ v, 0 < ℓ v) (hχ : ∀ e k, 0 ≤ χ e k)

local notation "S" => skeleton hG w ℓ ρ χ
local notation "L" => localTime hG w ℓ ρ χ

include hw hc hpos hχ

/-- We preserve the same comparison constant between successive jump times. -/
theorem eventually_ratio_real (ht : Tendsto (fun n ↦ (S n).time) atTop atTop)
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ n in atTop, ∀ i ∈ I, ∀ j ∈ I, ε * (S n).localTime j ≤ (S n).localTime i) :
    ∀ᶠ t in atTop, ∀ i ∈ I, ∀ j ∈ I, ε * L j t ≤ L i t := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (S N).time] with t htN i hi j hj
  obtain ⟨n, hn, hl, hr⟩ := ht.exists_le_lt_succ htN
  have hb (v : V) : (S n).localTime v ≤ L v t ∧ L v t ≤ (S (n + 1)).localTime v := by
    rw [← localTime_skeleton_time hw hc hχ, ← localTime_skeleton_time hw hc hχ]
    exact ⟨sub_nonneg.mp (localTime_sub_mem_Icc hw hc hχ v hl).1,
      sub_nonneg.mp (localTime_sub_mem_Icc hw hc hχ v hr.le).1⟩
  by_cases hji : j = i
  · subst j
    have hp : 0 < (S n).localTime i := (hpos i).trans_le
      ((admissible_skeleton hw hc hχ n).2 i)
    exact mul_le_of_le_one_left (hp.le.trans (hb i).1)
      (le_of_mul_le_mul_right (by rw [one_mul]; exact hN n hn i hi i hi) hp)
  refine (mul_le_mul_of_nonneg_left (hb j).2 hε.le).trans (le_trans ?_ (hb i).1)
  by_cases hi' : i = (S n).pos
  · have hj' : j ≠ (S n).pos := hji ∘ (·.trans hi'.symm)
    rw [skeleton_succ_localTime, Function.update_of_ne hj']
    exact hN n hn i hi j hj
  · have hh := hN (n + 1) (hn.trans (Nat.le_succ n)) i hi j hj
    have he : (S (n + 1)).localTime i = (S n).localTime i := by
      rw [skeleton_succ_localTime, Function.update_of_ne hi']
    exact hh.trans_eq he

/-- The comparison at jump times holds for sums of local times at large real
times, with a constant uniform over the subsets. -/
theorem eventually_sum_ratio_real (ht : Tendsto (fun n ↦ (S n).time) atTop atTop)
    (hI : I.Finite) (hne : I.Nonempty)
    (hpair : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∀ i ∈ I, ∀ j ∈ I,
      ε * (S n).localTime j ≤ (S n).localTime i) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ t in atTop, ∀ U W : Finset V, (U : Set V) ⊆ I →
      (W : Set V) ⊆ I → U.Nonempty → γ * (∑ j ∈ W, L j t) ≤ ∑ i ∈ U, L i t := by
  obtain ⟨ε, hε, h⟩ := hpair
  refine exists_sum_ratio_of_pair hI hne (fun t v ↦ L v t) ?_
    ⟨ε, hε, eventually_ratio_real hw hc hpos hχ ht hε h⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t h0 i _
  exact (hpos i).le.trans (localTime_mem_Icc hw hc hχ i h0).1

/-- In particular, we may select the sets of smallest and largest total
local time separately at each time. We bound the ratio in both directions
before taking its real limit inferior. -/
theorem liminf_sum_ratio_pos (ht : Tendsto (fun n ↦ (S n).time) atTop atTop)
    (hI : I.Finite) (hne : I.Nonempty)
    (hpair : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∀ i ∈ I, ∀ j ∈ I,
      ε * (S n).localTime j ≤ (S n).localTime i)
    (U W : ℝ → Finset V)
    (hU : ∀ᶠ t in atTop, (U t : Set V) ⊆ I ∧ (U t).Nonempty)
    (hW : ∀ᶠ t in atTop, (W t : Set V) ⊆ I ∧ (W t).Nonempty) :
    0 < liminf (fun t ↦ (∑ i ∈ U t, L i t) / (∑ j ∈ W t, L j t)) atTop := by
  obtain ⟨γ, hγ, h⟩ := eventually_sum_ratio_real hw hc hpos hχ ht hI hne hpair
  let r := fun t ↦ (∑ i ∈ U t, L i t) / (∑ j ∈ W t, L j t)
  have hb : ∀ᶠ t in atTop, γ ≤ r t ∧ r t ≤ 1 / γ := by
    filter_upwards [h, hU, hW, eventually_ge_atTop (0 : ℝ)] with t h' hu hw' h0
    have hp : 0 < ∑ j ∈ W t, L j t :=
      sum_pos (fun j _ ↦ (hpos j).trans_le (localTime_mem_Icc hw hc hχ j h0).1) hw'.2
    refine ⟨(le_div_iff₀ hp).mpr (h' _ _ hu.1 hw'.1 hu.2), (div_le_div_iff₀ hp hγ).mpr ?_⟩
    rw [mul_comm, one_mul]
    exact h' _ _ hw'.1 hu.1 hw'.2
  have hu : IsBoundedUnder (· ≤ ·) atTop r :=
    isBoundedUnder_of_eventually_le (a := 1 / γ) (hb.mono fun _ h₁ ↦ h₁.2)
  exact hγ.trans_le (le_liminf_of_le hu.isCoboundedUnder_ge (hb.mono fun _ h₁ ↦ h₁.1))

end NonlinearVRJP
