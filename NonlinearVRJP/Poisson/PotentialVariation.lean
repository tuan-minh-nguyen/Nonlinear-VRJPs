/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.Potential

/-!
# Variation of the potential when one jump rate changes

For the derivative estimates in Lemmas 5.4 and 5.6 (`paper/main.tex`, lines
996–1005 and 1291–1304), we compare two arrays of jump rates which agree
away from `k`. We add a constant at `k` to the difference of the potentials
and apply the maximum principle. We then estimate the change in κ, the
potential difference multiplied by the sum of the rates (lines 877–878).
-/

public section

open Finset

namespace NonlinearVRJP.Poisson

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {r r' : V → ℝ}

private lemma gen_shift_nonneg {u u' : V → ℝ} {k : V} {C : ℝ}
    (hagree : ∀ v, v ≠ k → r' v = r v)
    (hgen : ∀ l, l ≠ k → gen G r' u' l = gen G r u l)
    (hbound : ∀ l, (r' k - r k) * (u k - u l) ≤ r' k * C)
    (l : V) (hl : l ≠ k) :
    0 ≤ gen G r' (fun v ↦ u' v - u v + if v = k then C else 0) l := by
  calc
    0 = gen G r' u' l - gen G r u l := by rw [hgen l hl, sub_self]
    _ ≤ _ := by
      unfold gen
      rw [← sum_sub_distrib]
      refine sum_le_sum fun v _ ↦ ?_
      simp only [ite_eq_right hl]
      by_cases hv : v = k
      · subst v
        rw [ite_eq_left rfl]
        linarith only [hbound l]
      · rw [ite_eq_right hv, hagree v hv]
        exact le_of_eq (by ring)

omit [DecidableEq V] in
private lemma sum_mul_sub_change {k : V} (hagree : ∀ v, v ≠ k → r' v = r v)
    (hr' : ∀ v, 0 < r' v) {A A' B : ℝ} (hA : |A| ≤ B)
    (hAA' : |A' - A| ≤ |r' k - r k| / r' k * B) :
    |(∑ v, r' v) * A' - (∑ v, r v) * A| ≤
    |r' k - r k| * ((∑ v, r' v) / r' k + 1) * B := by
  have hsum : (∑ v, r' v) - (∑ v, r v) = r' k - r k := by
    rw [← sum_sub_distrib]
    exact sum_eq_single_of_mem k (mem_univ _) (fun v _ hv ↦ sub_eq_zero.mpr (hagree v hv))
  have hp : 0 ≤ ∑ v, r' v := sum_nonneg fun v _ ↦ (hr' v).le
  calc
    _ = |(∑ v, r' v) * (A' - A) + ((∑ v, r' v) - (∑ v, r v)) * A| := by congr 1; ring
    _ ≤ _ := by
      rw [hsum]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hp]
      refine (add_le_add (mul_le_mul_of_nonneg_left hAA' hp)
        (mul_le_mul_of_nonneg_left hA (abs_nonneg _))).trans (le_of_eq ?_)
      ring

variable (hconn : G.Connected) (hr : ∀ v, 0 < r v) (hr' : ∀ v, 0 < r' v)

private lemma potential_sub_change_le (i j k h : V) (hagree : ∀ v, v ≠ k → r' v = r v) :
    (potential hconn hr i j k - potential hconn hr i j h) -
      (potential hconn hr' i j k - potential hconn hr' i j h) ≤
    |r' k - r k| / r' k * (potential hconn hr i j i - potential hconn hr i j j) := by
  let u := potential hconn hr i j
  let u' := potential hconn hr' i j
  let C := |r' k - r k| / r' k * (u i - u j)
  have hgen (l) (hl : l ≠ k) : gen G r' u' l = gen G r u l := by
    apply mul_left_cancel₀ (hr' l).ne'
    rw [weighted_gen_potential, hagree l hl, weighted_gen_potential]
  have hbound (l) : (r' k - r k) * (u k - u l) ≤ r' k * C := by
    refine (le_abs_self _).trans ?_
    unfold C
    rw [abs_mul, ← mul_assoc, mul_div_cancel₀ _ (hr' k).ne']
    exact mul_le_mul_of_nonneg_left (abs_sub_potential_le hconn hr i j k l) (abs_nonneg _)
  have hmax := le_of_gen_nonneg hconn hr' (gen_shift_nonneg hagree hgen hbound) h
  change (u k - u h) - (u' k - u' h) ≤ C
  by_cases hh : h = k
  · rw [hh, sub_self, sub_self, sub_self]
    exact mul_nonneg (div_nonneg (abs_nonneg _) (hr' k).le)
      (sub_nonneg.mpr (right_le_potential hconn hr i j i))
  · simp only [ite_eq_right hh, ite_true, add_zero] at hmax
    linarith only [hmax]

/-- We vary the rate at `k` and bound the change in the potential difference
between `k` and any other vertex `h`. -/
theorem abs_potential_sub_change_le (i j k h : V) (hagree : ∀ v, v ≠ k → r' v = r v) :
    |(potential hconn hr' i j k - potential hconn hr' i j h) -
      (potential hconn hr i j k - potential hconn hr i j h)| ≤
    |r' k - r k| / r' k * (potential hconn hr i j i - potential hconn hr i j j) := by
  refine abs_sub_le_iff.mpr ⟨?_, potential_sub_change_le hconn hr hr' i j k h hagree⟩
  have hs := potential_sub_change_le hconn hr hr' j i k h hagree
  simp only [potential_swap hconn hr i j, potential_swap hconn hr' i j] at hs
  linarith only [hs]

/-- A finite difference estimate for κ when only the rate at `k` varies. -/
theorem abs_sum_mul_potential_sub_change_le (i j k h : V)
    (hagree : ∀ v, v ≠ k → r' v = r v) :
    |(∑ v, r' v) * (potential hconn hr' i j k - potential hconn hr' i j h) -
      (∑ v, r v) * (potential hconn hr i j k - potential hconn hr i j h)| ≤
    |r' k - r k| * ((∑ v, r' v) / r' k + 1) *
      (potential hconn hr i j i - potential hconn hr i j j) :=
  sum_mul_sub_change hagree hr' (abs_sub_potential_le hconn hr i j k h)
    (abs_potential_sub_change_le hconn hr hr' i j k h hagree)

end NonlinearVRJP.Poisson
