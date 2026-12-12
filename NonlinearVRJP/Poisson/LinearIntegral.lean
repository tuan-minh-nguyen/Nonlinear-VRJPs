/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.ShiftedTail
import NonlinearVRJP.Poisson.DoublingIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrating a rate with a linearly bounded integral

In Proposition 5.7 (`paper/main.tex`, lines 1455–1526) the sum of the rates
at the neighbours of the current vertex may be large. We need only a linear
upper bound on its time integral. On each interval from `u` to `2u` we
compare the weights with the weight at the left endpoint.
-/

public section

open MeasureTheory Filter Set

namespace NonlinearVRJP

variable {w f g : ℝ → ℝ} {a c q B C : ℝ} {p : ℕ}

/-- We compare the integral of a nonnegative function dominated by
`B * g(x) / w(x+a)^p` with a shifted tail integral. -/
theorem eventually_integral_le_of_linear (hw : ∀ u, c ≤ u → 0 < w u)
    (hm : MonotoneOn w (Ici c)) (hC : ContinuousOn w (Ici c))
    (hint : IntegrableOn (fun u ↦ (w u)⁻¹) (Ici c)) (hp : 1 ≤ p)
    (ha : 0 ≤ a) (hq : 0 < q) (hscale : ∀ᶠ s in atTop, q ≤ w (1 / 2 * s) / w s)
    (hB : 0 < B) (hc : 0 < C)
    (hf : ∀ u, 0 ≤ u → IntervalIntegrable f volume 0 u)
    (hg : ∀ u, 0 ≤ u → IntervalIntegrable g volume 0 u)
    (hg0 : ∀ u, 0 ≤ u → 0 ≤ g u)
    (hlin : ∀ᶠ u in atTop, (∫ x in (0 : ℝ)..u, g x) ≤ C * (1 + u))
    (hbound : ∀ᶠ u in atTop, 0 ≤ f u ∧ f u ≤ B / w (u + a) ^ p * g u) :
    ∀ᶠ t in atTop, IntegrableOn f (Ioi t) ∧
      (∫ x in Ioi t, f x) ≤ 3 * C * B / q ^ p * reciprocalTail w p (t + a) := by
  have hs : Tendsto (fun x : ℝ ↦ x + a) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ (eventually_ge_atTop (b - a)).mono fun _ h ↦ sub_le_iff_le_add.mp h
  have hhalf := hs.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlin.and (hbound.and
    ((hs.eventually hscale).and ((hs.eventually (eventually_ge_atTop c)).and
      (hhalf.eventually (eventually_ge_atTop c))))))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with t ht ht1
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  let D := 3 * C * B / q ^ p
  let F := fun x ↦ D * (w (x + a) ^ p)⁻¹
  have hD : 0 < D := by unfold D; positivity
  have hF : IntegrableOn F (Ioi t) :=
    Integrable.const_mul (integrableOn_inv_weight_pow_add hw hm hC hint hp
      (show c ≤ t + a from (hN t ht).2.2.2.1)) D
  have hpos (x) (hx : t ≤ x) := hw (x + a) (hN x (ht.trans hx)).2.2.2.1
  have hstep (u : ℝ) (hu : t ≤ u) :
      (∫ x in u..2*u, f x) ≤ ∫ x in u..2*u, F x := by
    have hu1 := ht1.trans hu
    have hu0 := ht0.le.trans hu
    have hu2 : u ≤ 2 * u := by linarith
    have h2 := hu0.trans hu2
    have hg' := (hg u hu0).symm.trans (hg _ h2)
    have hgl : (∫ x in u..2*u, g x) ≤ 3 * C * u := by
      have hn := intervalIntegral.integral_nonneg (μ := volume) hu0 (f := g) (fun x hx ↦ hg0 x hx.1)
      have he := intervalIntegral.integral_add_adjacent_intervals (hg u hu0) hg'
      have hh := (hN (2 * u) (ht.trans (hu.trans hu2))).1
      linarith only [he, hh, hn, mul_le_mul_of_nonneg_left hu1 hc.le]
    let K := B / w (u + a) ^ p
    have hk : 0 < K := div_pos hB (pow_pos (hpos _ hu) _)
    have hfK (x) (hx : x ∈ Icc u (2 * u)) : f x ≤ K * g x := by
      have hux := add_le_add_left hx.1 a
      have hcu := (hN u (ht.trans hu)).2.2.2.1
      have hle := pow_le_pow_left₀ (hpos u hu).le (hm hcu (hcu.trans hux) hux) p
      exact (hN x (ht.trans (hu.trans hx.1))).2.1.2.trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hB.le
          (pow_pos (hpos u hu) p) hle) (hg0 x (hu0.trans hx.1)))
    have hKF (x) (hx : x ∈ Icc u (2 * u)) : 3 * C * K ≤ F x := by
      have htx := hu.trans hx.1
      obtain ⟨hr, _, hl⟩ := (hN x (ht.trans htx)).2.2
      have hlt : 1 / 2 * (x + a) ≤ u + a := by linarith only [hx.2, ha]
      have hq' := ((le_div_iff₀ (hpos x htx)).mp hr).trans (hm hl (hl.trans hlt) hlt)
      unfold F K D
      rw [← mul_div_assoc, ← div_eq_mul_inv, div_div, ← mul_pow]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos (mul_pos hq (hpos x htx)) p)
        (pow_le_pow_left₀ (mul_pos hq (hpos x htx)).le hq' p)
    have hFi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hu2).mpr
      (hF.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hu)))
    calc
      _ ≤ ∫ x in u..2*u, K * g x :=
        intervalIntegral.integral_mono_on hu2 ((hf u hu0).symm.trans (hf _ h2))
          (hg'.const_mul K) hfK
      _ ≤ K * (3 * C * u) := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left hgl hk.le
      _ = ∫ _x in u..2*u, 3 * C * K := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      _ ≤ _ := intervalIntegral.integral_mono_on hu2 intervalIntegrable_const hFi hKF
  obtain ⟨hi, hle⟩ := integrableOn_and_integral_le_of_doubling ht0
    (fun x hx ↦ (hf t ht0.le).symm.trans (hf x (ht0.le.trans hx)))
    (fun x hx ↦ (hN x (ht.trans hx)).2.1.1) hF
    (fun x hx ↦ mul_nonneg hD.le (inv_pos.mpr (pow_pos (hpos x hx) p)).le) hstep
  refine ⟨hi, hle.trans_eq ?_⟩
  unfold F
  rw [integral_const_mul, integral_inv_weight_pow_add]

end NonlinearVRJP
