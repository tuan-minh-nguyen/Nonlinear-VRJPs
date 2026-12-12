/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.EdgeClocks
import Mathlib.Algebra.BigOperators.Field

/-!
# Balance of the crossing counts

For the jump chain of `paper/main.tex`, lines 225–266, we sum the increments of a
function on the vertices and group them by directed edge. For the averaging argument
of Section 6 we then estimate the error incurred by replacing each crossing count
by its integrated rate at both endpoints of an interval.
-/

public section

open SimpleGraph Finset

namespace NonlinearVRJP

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
  (hG : ∀ v, (G.neighborSet v).Nonempty) (w : ℝ → ℝ) (ℓ : V → ℝ) (ρ : V)
  (χ : G.Dart → ℕ → ℝ)

/-- Summing the increments of `q` over all jumps up to the `n`th jump. -/
theorem sum_jumps_mul_sub (n : ℕ) (q : V → ℝ) :
    ∑ e : G.Dart, ((skeleton hG w ℓ ρ χ n).jumps e : ℝ) * (q e.snd - q e.fst) =
      q (skeleton hG w ℓ ρ χ n).pos - q ρ := by
  classical
  induction n with
  | zero => simp [SkeletonState.init]
  | succ n ih =>
    let s := skeleton hG w ℓ ρ χ n
    let t := skeleton hG w ℓ ρ χ (n + 1)
    let d : G.Dart := ⟨(s.pos, t.pos), adj_skeleton_pos_succ hG w ℓ ρ χ n⟩
    have he (e : G.Dart) :
        (t.jumps e : ℝ) * (q e.snd - q e.fst) =
        (s.jumps e : ℝ) * (q e.snd - q e.fst) +
          if e = d then q e.snd - q e.fst else 0 := by
      unfold t
      rw [skeleton_jumps_succ]
      by_cases h : e = d
      · subst e
        rw [ite_eq_left (And.intro rfl rfl), ite_eq_left rfl, Nat.cast_add_one, add_mul, one_mul]
      · have hn : ¬ (e.fst = s.pos ∧ e.snd = t.pos) :=
          fun heq ↦ h (Dart.ext _ _ (Prod.ext heq.1 heq.2))
        rw [ite_eq_right hn, ite_eq_right h, add_zero]
    change ∑ e : G.Dart, (t.jumps e : ℝ) * (q e.snd - q e.fst) = q t.pos - q ρ
    simp_rw [he]
    rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _)]
    change (∑ e : G.Dart, ((skeleton hG w ℓ ρ χ n).jumps e : ℝ) * (q e.snd - q e.fst)) +
      (q t.pos - q s.pos) = _
    rw [ih]
    unfold s
    ring

omit [Fintype V] in
private lemma abs_sub_le_two {q : V → ℝ} (hq : ∀ i, |q i| ≤ 1) (u v : V) :
    |q u - q v| ≤ 2 := by
  exact (abs_sub _ _).trans ((add_le_add (hq u) (hq v)).trans_eq one_add_one_eq_two)

omit [G.LocallyFinite] in
private lemma abs_sum_sub_sum_le {D η : ℝ} (hD : 0 < D) (hη : 0 < η)
    (S : G.Dart → ℕ) (A : G.Dart → ℝ)
    (hA : ∀ e, |(S e : ℝ) - A e| ≤ η / (8 * ((Fintype.card G.Dart : ℝ) + 1)) * D)
    (q : V → ℝ) (hq : ∀ i, |q i| ≤ 1) :
    |(∑ e, (S e : ℝ) * (q e.snd - q e.fst)) -
      ∑ e, A e * (q e.snd - q e.fst)| ≤ η / 4 * D := by
  let N := (Fintype.card G.Dart : ℝ)
  have hN : 0 < N + 1 := by unfold N; positivity
  let R := η / (8 * (N + 1)) * D
  have hR : 0 ≤ R := by unfold R; positivity
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _e : G.Dart, R * 2 := by
      refine sum_le_sum fun e _ ↦ ?_
      rw [← sub_mul, abs_mul]
      exact mul_le_mul (hA e) (abs_sub_le_two hq _ _) (abs_nonneg _) hR
    _ = N * (R * 2) := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ (N + 1) * (R * 2) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = η / 4 * D := by unfold R; field_simp; ring

/-- A uniform estimate for the sum over the directed edges of the increments of
any test function bounded by one, weighted by differences of rescaled rates. -/
theorem abs_sum_sub_div_mul_sub_le {D η : ℝ} (hD : 0 < D) (hη : 0 < η)
    (hscale : 2 / D ≤ η / 2) (a b : ℕ) (A B : G.Dart → ℝ)
    (ha : ∀ e, |((skeleton hG w ℓ ρ χ a).jumps e : ℝ) - A e| ≤
      η / (8 * ((Fintype.card G.Dart : ℝ) + 1)) * D)
    (hb : ∀ e, |((skeleton hG w ℓ ρ χ b).jumps e : ℝ) - B e| ≤
      η / (8 * ((Fintype.card G.Dart : ℝ) + 1)) * D)
    (q : V → ℝ) (hq : ∀ i, |q i| ≤ 1) :
    |∑ e : G.Dart, (B e / D - A e / D) * (q e.snd - q e.fst)| ≤ η := by
  have ha' := abs_sum_sub_sum_le hD hη _ A ha q hq
  have hb' := abs_sum_sub_sum_le hD hη _ B hb q hq
  rw [sum_jumps_mul_sub] at ha' hb'
  have heq : (∑ e : G.Dart, (B e / D - A e / D) * (q e.snd - q e.fst)) =
      ((∑ e, B e * (q e.snd - q e.fst)) - ∑ e, A e * (q e.snd - q e.fst)) / D := by
    rw [← sum_sub_distrib, Finset.sum_div]
    exact sum_congr rfl fun e _ ↦ by ring
  rw [heq, abs_div, abs_of_pos hD, div_le_iff₀ hD]
  have hq' := abs_sub_le_two hq (skeleton hG w ℓ ρ χ b).pos (skeleton hG w ℓ ρ χ a).pos
  rw [abs_le] at ha' hb' hq' ⊢
  rw [div_le_iff₀ hD] at hscale
  constructor <;> linarith only [ha'.1, ha'.2, hb'.1, hb'.2, hq'.1, hq'.2, hscale]

end NonlinearVRJP
