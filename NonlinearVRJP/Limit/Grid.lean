/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Real

/-!
# A bound for the modulus of continuity on a compact time interval

For tightness in Theorem 1.3 (`paper/main.tex`, lines 2286–2292),
we cover each pair of times at distance at most d by an interval of
length at most 2d with left endpoint on a deterministic grid. We bound
the probability of a large increment by summing over these intervals.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace NonlinearVRJP

variable {m : ℕ} {T d : ℝ≥0}

/-- We choose the first grid interval with right endpoint at least s,
then extend it one step to include t. -/
theorem exists_grid_interval (hm : 0 < m) (hT : T ≤ m * d)
    {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) (hdt : (t : ℝ) - s ≤ d) :
    ∃ k : Fin m, s ∈ Icc (k.val * d) (min T (k.val * d + 2 * d)) ∧
      t ∈ Icc (k.val * d) (min T (k.val * d + 2 * d)) := by
  have hlast : s ≤ ((m - 1 + 1 : ℕ) : ℝ≥0) * d := by
    rw [Nat.sub_add_cancel hm]
    exact hst.trans (ht.trans hT)
  have hex : ∃ k : ℕ, s ≤ ((k + 1 : ℕ) : ℝ≥0) * d := ⟨m - 1, hlast⟩
  let k := Nat.find hex
  have hkm : k < m := (Nat.find_min' hex hlast).trans_lt (Nat.sub_lt hm one_pos)
  have hlow : k * d ≤ s := by
    cases hk : k with
    | zero => simp
    | succ l =>
      have hl : l < Nat.find hex := by rw [show Nat.find hex = l + 1 from hk]; exact l.lt_succ_self
      exact (lt_of_not_ge (Nat.find_min hex hl)).le
  have hu : s ≤ k * d + d := by
    have h : s ≤ ((k + 1 : ℕ) : ℝ≥0) * d := Nat.find_spec hex
    rwa [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at h
  have ht' : t ≤ s + d := sub_le_iff_le_add'.mp hdt
  have hhigh : t ≤ min T (k * d + 2 * d) := by
    rw [two_mul, ← add_assoc]
    exact le_min ht (ht'.trans (add_le_add hu le_rfl))
  exact ⟨⟨k, hkm⟩, ⟨hlow, hst.trans hhigh⟩, ⟨hlow.trans hst, hhigh⟩⟩

/-- A modulus bound from the probability of an excursion away from each
left endpoint. No measurability of a supremum is needed. -/
theorem measureReal_modulus_le {Ω : Type*} [MeasurableSpace Ω] {ε D : ℝ}
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hm : 0 < m) (hd : 0 < d) (hT : T ≤ m * d) (hD : 0 ≤ D)
    (h : ∀ s t : ℝ≥0, s ≤ t → t ≤ T → (t : ℝ) - s ≤ 2 * d →
      P.real {ω | ∃ u ∈ Icc s t, ε < |X u ω - X s ω|} ≤ D) :
    P.real {ω | ∃ s t : ℝ≥0, s ≤ t ∧ t ≤ T ∧ (t : ℝ) - s ≤ d ∧
      2 * ε < |X t ω - X s ω|} ≤ m * D := by
  let a (k : Fin m) := k.val * d
  let b (k : Fin m) := min T (a k + 2 * d)
  let A (k : Fin m) := {ω | ∃ u ∈ Icc (a k) (b k), ε < |X u ω - X (a k) ω|}
  have ha (k : Fin m) : P.real (A k) ≤ D := by
    by_cases hk : a k ≤ T
    · have hab : a k ≤ b k := le_min hk (le_add_of_nonneg_right (mul_pos zero_lt_two hd).le)
      refine h (a k) (b k) hab (min_le_left _ _) (sub_le_iff_le_add'.mpr ?_)
      have hle : b k ≤ a k + 2 * d := min_le_right _ _
      exact_mod_cast hle
    have he : A k = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ω ⟨u, hu, -⟩
      exact hk (hu.1.trans (hu.2.trans (min_le_left _ _)))
    simpa [he] using hD
  refine le_trans (measureReal_mono (s₂ := ⋃ k, A k) ?_) ?_
  · rintro ω ⟨s, t, hst, ht, hdt, hω⟩
    obtain ⟨k, hs, ht'⟩ := exists_grid_interval hm hT hst ht hdt
    refine mem_iUnion.mpr ⟨k, ?_⟩
    by_contra hbad
    have hu (u : ℝ≥0) (hu : u ∈ Icc (a k) (b k)) : |X u ω - X (a k) ω| ≤ ε :=
      le_of_not_gt fun hlt ↦ hbad ⟨u, hu, hlt⟩
    rw [two_mul] at hω
    exact hω.not_ge ((abs_sub_le _ (X (a k) ω) _).trans
      (add_le_add (hu t ht') ((abs_sub_comm _ _).le.trans (hu s hs))))
  · refine (measureReal_iUnion_fintype_le A).trans ?_
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun k _ ↦ ha k)

end NonlinearVRJP
