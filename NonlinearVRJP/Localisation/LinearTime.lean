/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.IntegratedRate

/-!
# Linear growth at the vertices of infinite local time

For the proof of Theorem 5.8 (`paper/main.tex`, lines 2117–2136),
we sum the local times over the finite range of the path. The sum over
the visited vertices of finite local time is bounded. By comparing each
of the remaining local times with their sum, we obtain a common positive
lower bound on their ratios to elapsed time for all sufficiently large times.
-/

public section

open SimpleGraph Finset Filter
open scoped ENNReal

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ} {c : ℝ}

local notation "S" => skeleton hG w ℓ ρ χ
local notation "L" => localTime hG w ℓ ρ χ
local notation "I" => (Set.ofPred fun i ↦ totalLocalTime hG w ℓ ρ χ i = ⊤)

/-- Conservation of local time on any finite set containing every visited vertex. -/
theorem sum_localTime_of_range_subset (hw : ∀ t, c ≤ t → 0 < w t)
    (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e k, 0 ≤ χ e k)
    (htend : Tendsto (fun n ↦ (S n).time) atTop atTop)
    {R : Finset V} (hR : Set.range (fun n ↦ (S n).pos) ⊆ (R : Set V))
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ i ∈ R, L i t = ∑ i ∈ R, ℓ i + t := by
  classical
  obtain ⟨n, _, hl, hu⟩ := htend.exists_le_lt_succ (a := 0) (x := t) ht
  have hmem (k : ℕ) : (S k).pos ∈ R := hR (Set.mem_range_self k)
  have hs : ∑ i ∈ R, (S n).localTime i = ∑ i ∈ R, ℓ i + (S n).time := by
    simp_rw [skeleton_localTime_eq_sum, sum_add_distrib, skeleton_time_eq_sum]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_ite_eq, ite_eq_left (hmem k)]
  simp_rw [localTime_between_jumps hw hc hχ hl hu.le]
  rw [sum_add_distrib, hs, sum_ite_eq, ite_eq_left (hmem n)]
  ring

/-- If local time on any nonempty subset of the vertices of infinite local time
is eventually bounded below by a fixed positive proportion of the local time
on any other such subset, then each of these vertices has at least linear
growth of its local time. -/
theorem eventually_linear_of_finite_range (hw : ∀ t, c ≤ t → 0 < w t)
    (hc : ∀ v, c ≤ ℓ v) (hpos : ∀ v, 0 < ℓ v) (hχ : ∀ e k, 0 ≤ χ e k)
    (htend : Tendsto (fun n ↦ (S n).time) atTop atTop)
    (hf : (Set.range fun n ↦ (S n).pos).Finite)
    (hcomp : ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ t in atTop, ∀ U W : Finset V,
      (U : Set V) ⊆ I → (W : Set V) ⊆ I → U.Nonempty →
      γ * (∑ j ∈ W, L j t) ≤ ∑ i ∈ U, L i t) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ t in atTop, ∀ i ∈ I, a * t ≤ L i t := by
  classical
  let R := hf.toFinset
  have hR : Set.range (fun n ↦ (S n).pos) ⊆ (R : Set V) :=
    fun _ h ↦ hf.mem_toFinset.mpr h
  let W := R.filter fun i ↦ i ∈ I
  let D := R.filter fun i ↦ i ∉ I
  let M := fun i ↦ sSup (Set.range fun n ↦ (S n).localTime i)
  have hW : (W : Set V) ⊆ I := fun _ h ↦ (mem_filter.mp h).2
  have hinit : 0 ≤ ∑ i ∈ R, ℓ i := sum_nonneg fun i _ ↦ (hpos i).le
  obtain ⟨γ, hγ, hb⟩ := hcomp
  refine ⟨γ / 2, half_pos hγ, ?_⟩
  filter_upwards [hb, eventually_ge_atTop 0, eventually_ge_atTop (2 * ∑ i ∈ D, M i)]
    with t hcomp' ht hlarge
  have hD : ∑ i ∈ D, L i t ≤ ∑ i ∈ D, M i := by
    obtain ⟨n, hn⟩ := (htend.eventually (eventually_ge_atTop t)).exists
    refine sum_le_sum fun i hi ↦ ?_
    have hfin := (totalLocalTime_ne_top_iff (hG := hG) (w := w) (ℓ := ℓ) (ρ := ρ)
      (χ := χ) i).mp (mem_filter.mp hi).2
    have hbound : (S n).localTime i ≤ M i := le_csSup hfin (Set.mem_range_self n)
    rw [← localTime_skeleton_time hw hc hχ n i] at hbound
    exact (sub_nonneg.mp (localTime_sub_mem_Icc hw hc hχ i hn).1).trans hbound
  have hsum : (∑ i ∈ W, L i t) + (∑ i ∈ D, L i t) = (∑ i ∈ R, ℓ i) + t :=
    (sum_filter_add_sum_filter_not R (fun i ↦ i ∈ I) (fun i ↦ L i t)).trans
      (sum_localTime_of_range_subset hw hc hχ htend hR ht)
  have hhalf : t / 2 ≤ ∑ i ∈ W, L i t := by linarith only [hD, hsum, hinit, hlarge]
  intro i hi
  have hsub : (({i} : Finset V) : Set V) ⊆ I := by simpa using hi
  have hi' := hcomp' {i} W hsub hW (singleton_nonempty i)
  rw [sum_singleton] at hi'
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hhalf hγ.le).trans hi'

end NonlinearVRJP
