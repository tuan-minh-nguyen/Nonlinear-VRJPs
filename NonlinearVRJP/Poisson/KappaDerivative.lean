/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.KappaCurve
import NonlinearVRJP.Poisson.PotentialVariation
import NonlinearVRJP.Poisson.VariationDerivative

/-!
# Derivative estimates for κ

In Lemmas 5.4 and 5.6 (`paper/main.tex`, lines 996–1005 and 1291–1304)
we vary the local time at `k`. We first bound the derivative by the difference
of the potential at the two endpoints. We then apply the bounds for adjacent
vertices and for vertices at distance two. At the minimum admissible local
time the derivative is taken from the right.
-/

public section

open Finset Set

namespace NonlinearVRJP.Poisson

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (hconn : G.Connected) {r : V → ℝ} (hr : ∀ v, 0 < r v) {w : ℝ → ℝ} {c x : ℝ}
  (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c))
  (hx : c ≤ x) (hd : DifferentiableWithinAt ℝ w (Ici c) x)

local notation "u" => potential hconn hr
local notation "W" => (∑ v, r v)

include hconn hr hw hm hx hd

/-- The bound depends on the oscillation of the potential and the logarithmic
derivative of the weight at the vertex where the local time varies. -/
theorem abs_derivWithin_kappaCurve_le (i j k h : V) (he : w x = r k) :
    |derivWithin (kappaCurve G r w i j k h) (Ici c) x| ≤
      2 * derivWithin w (Ici c) x * W / r k * (u i j i - u i j j) := by
  let R := fun t ↦ Function.update r k (w t)
  let B := fun t ↦ ((∑ v, R t v) / w t + 1) * (u i j i - u i j j)
  have hR : R x = r := by simp [R, he]
  have hB : ContinuousWithinAt B (Ici c) x := by
    have hsum : DifferentiableWithinAt ℝ (fun t ↦ ∑ v, R t v) (Ici c) x := by
      exact DifferentiableWithinAt.fun_sum fun v _ ↦
        differentiableWithinAt_pi.mp (differentiableWithinAt_rate_update r k hd) v
    exact ((hsum.continuousWithinAt.div hd.continuousWithinAt
      (hw x hx).ne').add continuousWithinAt_const).mul continuousWithinAt_const
  have hh (t : ℝ) (ht : c ≤ t) :
      |kappaCurve G r w i j k h t - kappaCurve G r w i j k h x| ≤ |w t - w x| * B t := by
    have hrt : ∀ v, 0 < R t v := updated_rate_pos hr k (hw t ht)
    have heq : R t k = w t := Function.update_self _ _ _
    have hκ : kappaCurve G r w i j k h t = kappa hconn hrt i j k h := by
      simp only [kappaCurve, R, hitAt_eq_hit hconn hrt, kappa]
    rw [hκ, kappaCurve_eq_kappa hconn hr i j k h he,
      kappa_eq_sum_mul_sub_potential, kappa_eq_sum_mul_sub_potential]
    have hvar := abs_sum_mul_potential_sub_change_le hconn hr hrt i j k h
      (fun v hv ↦ Function.update_of_ne hv _ _)
    rw [heq, mul_assoc] at hvar
    unfold B
    rw [he]
    exact hvar
  have hb := abs_derivWithin_le_of_variation hx
    (differentiableWithinAt_kappaCurve hconn hr i j k h he hd) hd.hasDerivWithinAt hB hh
  have hp : 0 ≤ derivWithin w (Ici c) x := hm.derivWithin_nonneg
  have hle : 1 ≤ W / r k := (one_le_div (hr k)).mpr
    (single_le_sum (f := r) (fun v _ ↦ (hr v).le) (mem_univ k))
  unfold B at hb
  rw [abs_of_nonneg hp, he, hR, ← mul_assoc] at hb
  refine hb.trans (mul_le_mul_of_nonneg_right ?_
    (sub_nonneg.mpr (potential_le_left hconn hr i j j)))
  rw [mul_div_assoc, mul_assoc]
  linarith only [mul_le_mul_of_nonneg_left hle hp]

/-- Lemma 5.4, line 1002. The constant 2 suffices for every degree. -/
theorem abs_derivWithin_kappaCurve_le_of_adj {i j : V} (hij : G.Adj i j)
    (k h : V) (he : w x = r k) :
    |derivWithin (kappaCurve G r w i j k h) (Ici c) x| ≤
      2 * derivWithin w (Ici c) x * W / (r k * r i * r j) := by
  have h0 : 0 ≤ derivWithin w (Ici c) x := hm.derivWithin_nonneg
  have hp : 0 ≤ W := sum_nonneg fun v _ ↦ (hr v).le
  refine (abs_derivWithin_kappaCurve_le hconn hr hw hm hx hd i j k h he).trans
    ((mul_le_mul_of_nonneg_left (potential_sub_le_of_adj hconn hr hij)
      (div_nonneg (by positivity) (hr k).le)).trans_eq ?_)
  rw [div_mul_div_comm, mul_one, mul_assoc (r k)]

/-- Lemma 5.6, line 1302. With rates bounded below by `b` we can take
`4 / b` as the constant in both upper bounds. -/
theorem abs_derivWithin_kappaCurve_le_of_dist_eq_two {i j : V} (hij : G.dist i j = 2)
    {b : ℝ} (hb : 0 < b) (hl : ∀ v, b ≤ r v) (k h : V) (he : w x = r k) :
    |derivWithin (kappaCurve G r w i j k h) (Ici c) x| ≤
      (4 / b) * (derivWithin w (Ici c) x / r k) * (W / min (r i) (r j)) := by
  have h0 : 0 ≤ derivWithin w (Ici c) x := hm.derivWithin_nonneg
  have hp : 0 ≤ W := sum_nonneg fun v _ ↦ (hr v).le
  refine (abs_derivWithin_kappaCurve_le hconn hr hw hm hx hd i j k h he).trans
    ((mul_le_mul_of_nonneg_left (potential_sub_le_of_dist_eq_two hconn hr hij hb hl)
      (div_nonneg (by positivity) (hr k).le)).trans_eq ?_)
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
  congr 1 <;> ring

end NonlinearVRJP.Poisson
