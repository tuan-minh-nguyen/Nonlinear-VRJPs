/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.NeighbourTimes

/-!
# Balance between arrivals and departures at a vertex

For Proposition 5.9 (`paper/main.tex`, lines 1623–1732), we compare the outgoing
integrated rate through jump `n + 1` with the incoming integrated rate through
jump `n`. We then bound the latter by the current weight at the vertex times
the total local time of its neighbours.
-/

public section

noncomputable section

open SimpleGraph Finset Filter Topology

namespace NonlinearVRJP

private lemma exists_clock_error {x : ℕ → ℝ}
    (hx : Tendsto (fun m : ℕ ↦ (∑ k ∈ range m, x k) / m) atTop (𝓝 1)) :
    ∃ C : ℝ, ∀ m : ℕ, (m : ℝ) ≤ 2 * (∑ k ∈ range m, x k) + C ∧
      (∑ k ∈ range (m + 1), x k) ≤ 2 * (m : ℝ) + C := by
  let S (m : ℕ) := ∑ k ∈ range m, x k
  let E (m : ℕ) := max (m - 2 * S m) (S (m + 1) - 2 * m)
  have he : ∀ᶠ m : ℕ in atTop, E m ≤ 2 := by
    have ht := (tendsto_order.mp hx).2 2 (by norm_num)
    filter_upwards [(tendsto_order.mp hx).1 (1 / 2) (by norm_num),
      (tendsto_add_atTop_nat 1).eventually ht, eventually_gt_atTop 0] with m hl hu hm
    have h1 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have h2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have ha : (1 : ℝ) / 2 * m < S m := (lt_div_iff₀ h1).mp hl
    have hb : S (m + 1) < 2 * ((m + 1 : ℕ) : ℝ) := (div_lt_iff₀ h2).mp hu
    rw [Nat.cast_add_one] at hb
    exact max_le (by linarith only [ha]) (by linarith only [hb])
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  obtain ⟨B, hB⟩ := ((Set.finite_Iio N).image E).bddAbove
  refine ⟨max B 2, fun m ↦ ?_⟩
  have hm : E m ≤ max B 2 := by
    rcases lt_or_ge m N with h | h
    · exact (hB ⟨m, h, rfl⟩).trans (le_max_left _ _)
    · exact (hN m h).trans (le_max_right _ _)
  exact ⟨sub_le_iff_le_add'.mp (max_le_iff.mp hm).1,
    sub_le_iff_le_add'.mp (max_le_iff.mp hm).2⟩

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {ρ : V} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {χ : G.Dart → ℕ → ℝ} {c : ℝ}

local notation "S" => skeleton hG w ℓ ρ χ

private def departures (i : V) (s : SkeletonState G) : ℝ :=
  ∑ j : G.neighborSet i, (s.jumps ⟨(i,j), j.2⟩ : ℝ)

private def arrivals (i : V) (s : SkeletonState G) : ℝ :=
  ∑ j : G.neighborSet i, (s.jumps ⟨(j,i), (show G.Adj i j from j.2).symm⟩ : ℝ)

open Classical in
private lemma departures_succ (i : V) (n : ℕ) :
    departures i (S (n+1)) = departures i (S n) + if i = (S n).pos then 1 else 0 := by
  let D (j : G.neighborSet i) : G.Dart := ⟨(i,j), j.2⟩
  have hstep (j : G.neighborSet i) :
      ((S (n+1)).jumps (D j) : ℝ) = ((S n).jumps (D j) : ℝ) +
        if i = (S n).pos ∧ j.val = (S (n+1)).pos then 1 else 0 := by
    rw [skeleton_jumps_succ]
    dsimp only [D]
    split <;> simp
  change (∑ j, ((S (n+1)).jumps (D j) : ℝ)) = _
  simp_rw [hstep, sum_add_distrib]
  refine congrArg (departures i (S n) + ·) ?_
  by_cases h : i = (S n).pos
  · let j : G.neighborSet i := ⟨(S (n+1)).pos, h.symm ▸ adj_skeleton_pos_succ hG w ℓ ρ χ n⟩
    have hj (k : G.neighborSet i) : k.val = (S (n+1)).pos ↔ k = j := by
      change k.val = j.val ↔ _
      exact Subtype.ext_iff.symm
    simp only [h, true_and, hj, sum_ite_eq', mem_univ, ite_true]
  · simp [h]

open Classical in
private lemma arrivals_succ (i : V) (n : ℕ) :
    arrivals i (S (n+1)) = arrivals i (S n) + if i = (S (n+1)).pos then 1 else 0 := by
  let D (j : G.neighborSet i) : G.Dart := ⟨(j,i), (show G.Adj i j from j.2).symm⟩
  have hstep (j : G.neighborSet i) :
      ((S (n+1)).jumps (D j) : ℝ) = ((S n).jumps (D j) : ℝ) +
        if j.val = (S n).pos ∧ i = (S (n+1)).pos then 1 else 0 := by
    rw [skeleton_jumps_succ]
    dsimp only [D]
    split <;> simp
  change (∑ j, ((S (n+1)).jumps (D j) : ℝ)) = _
  simp_rw [hstep, sum_add_distrib]
  refine congrArg (arrivals i (S n) + ·) ?_
  by_cases h : i = (S (n+1)).pos
  · let j : G.neighborSet i := ⟨(S n).pos, h.symm ▸ (adj_skeleton_pos_succ hG w ℓ ρ χ n).symm⟩
    have hj (k : G.neighborSet i) : k.val = (S n).pos ↔ k = j := by
      change k.val = j.val ↔ _
      exact Subtype.ext_iff.symm
    simp only [h, and_true, hj, sum_ite_eq', mem_univ, ite_true]
  · simp [h]

private lemma departures_le_arrivals_add_one (i : V) (n : ℕ) :
    departures i (S (n+1)) ≤ arrivals i (S n) + 1 := by
  classical
  induction n with
  | zero =>
    rw [departures_succ]
    simp only [departures, arrivals, skeleton_zero, SkeletonState.init, Nat.cast_zero,
      sum_const_zero, zero_add]
    by_cases h : i = ρ <;> simp [h]
  | succ n ih =>
    rw [departures_succ, arrivals_succ]
    linarith only [ih]

/-- When the local time of the neighbourhood tends to infinity we can estimate the
outgoing integrated rate one jump ahead using only local times at the present jump.
We require convergence of clock averages but no independence assumption. -/
theorem eventually_outgoingRate_le (hw : ∀ t, c ≤ t → 0 < w t)
    (hm : MonotoneOn w (Set.Ici c)) (hc : ∀ v, c ≤ ℓ v) (hpos : ∀ v, 0 < ℓ v)
    (hχ : ∀ e k, 0 ≤ χ e k)
    (havg : ∀ e, Tendsto (fun m : ℕ ↦ (∑ k ∈ range m, χ e k) / m) atTop (𝓝 1))
    (i : V) (hY : Tendsto (fun n ↦ neighbourTime G i (S n)) atTop atTop) :
    ∀ᶠ n in atTop, outgoingRate i χ (S (n + 1)) ≤
      8 * w ((S n).localTime i) * neighbourTime G i (S n) := by
  choose C hC using fun e ↦ exists_clock_error (x := χ e) (havg e)
  let E (j : G.neighborSet i) : G.Dart := ⟨(j,i), (show G.Adj i j from j.2).symm⟩
  let F := G.dartOfNeighborSet i
  let Cin := ∑ j : G.neighborSet i, C (E j)
  let Cout := ∑ j : G.neighborSet i, C (F j)
  have hout (n : ℕ) : outgoingRate i χ (S n) ≤ 2 * departures i (S n) + Cout := by
    unfold outgoingRate departures Cout
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun j _ ↦ (skeleton_consumed_bounds hw hc hχ (F j) n).2.trans
      (hC (F j) ((S n).jumps (F j))).2
  have hlow (n : ℕ) : c ≤ (S n).localTime i :=
    (hc i).trans ((admissible_skeleton hw hc hχ n).2 i)
  have hin (n : ℕ) :
      arrivals i (S n) ≤ 2 * w ((S n).localTime i) * neighbourTime G i (S n) + Cin := by
    unfold arrivals neighbourTime Cin
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ ↦ ?_
    have ha : (S n).consumed χ (E j) ≤ w ((S n).localTime i) * (S n).localTime j :=
      (skeleton_consumed_comparison hw hm hc hχ (E j) n).2.trans
        (mul_le_mul_of_nonneg_left (sub_le_self _ (hpos j).le) (hw _ (hlow n)).le)
    have hb := (skeleton_consumed_bounds (hG := hG) (ρ := ρ) hw hc hχ (E j) n).1.trans ha
    rw [mul_assoc]
    exact (hC (E j) ((S n).jumps (E j))).1.trans
      (add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num)) le_rfl)
  let B := 2 * Cin + 2 + Cout
  filter_upwards [hY.eventually (eventually_ge_atTop (B / (4 * w c)))] with n hn
  have hne := hw c le_rfl
  have hB : B ≤ 4 * w c * neighbourTime G i (S n) :=
    (div_le_iff₀' (by positivity : 0 < 4 * w c)).mp hn
  have hcomp : B ≤ 4 * w ((S n).localTime i) * neighbourTime G i (S n) :=
    hB.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hm le_rfl (hlow n) (hlow n)) (by norm_num))
      (neighbourTime_pos hw hc hχ hpos i n).le)
  unfold B at hcomp
  have hJ : departures i (S (n + 1)) ≤ arrivals i (S n) + 1 :=
    departures_le_arrivals_add_one i n
  linarith only [hout (n + 1), hJ, hin n, hcomp]

end NonlinearVRJP
