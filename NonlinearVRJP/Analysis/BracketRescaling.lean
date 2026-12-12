/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.MixedBracket
public import NonlinearVRJP.Analysis.PowerPotential
public import NonlinearVRJP.Poisson.BracketProcess
import NonlinearVRJP.Localisation.Visits

/-!
# Rescaling the mixed bracket

In the identity for quadratic covariation in `paper/main.tex`, lines 2266–2268,
we compare the rescaled walk with the original one at time n t. We polarize
the three bracket rates before changing the time variable. The factor D
is the multiplier of the original martingale in the approximation to
the transformed local times in lines 2251 and 2260–2264.
-/

public section

open Set MeasureTheory

namespace NonlinearVRJP

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [G.LocallyFinite] [DecidableRel G.Adj]

/-- We express the integral in line 2268 in terms of the original bracket
processes for the pairs (i, ρ), (j, ρ) and (i, j). The two sides agree
for every system of nonnegative clocks with divergent sums on each edge. -/
theorem integral_mixedBracket_rescaled (hconn : G.Connected)
    (g : ∀ v, (G.neighborSet v).Nonempty) {ϑ : V → ℝ} (hϑ : ∀ v, 0 < ϑ v)
    {α : ℝ} (hα : 1 < α) (ρ : V) {χ : G.Dart → ℕ → ℝ} (hχ : ∀ e k, 0 ≤ χ e k)
    (hdiv : ∀ e, ¬ BddAbove (Set.range fun m ↦ ∑ k ∈ Finset.range m, χ e k))
    {n : ℝ} (hn : 0 < n) {T : ℝ} (hT : 0 ≤ T) (i j : V) :
    let w := fun u : ℝ ↦ u ^ α
    let ℓ := fun v ↦ n * ϑ v
    let X := position g w ℓ ρ χ
    let L := localTime g w ℓ ρ χ
    let D := n ^ ((α + 1) / 2) * n ^ (α - 1)
    let B := fun a b ↦ ∫ u in (0 : ℝ)..n * T, bracketIntegrand g w ℓ ρ χ a b u
    (∫ s in (0 : ℝ)..T, mixedBracket G α i j ρ (X (n * s))
      (fun v ↦ L v (n * s) / n)) = D ^ 2 * (B i ρ + B j ρ - B i j) / 2 := by
  intro w ℓ X L D B
  let f := bracketIntegrand g w ℓ ρ χ
  let F := fun u ↦ f i ρ u + f j ρ u - f i j u
  have hV := hconn.nonempty
  obtain ⟨p, hp⟩ := Finite.exists_min ℓ
  have hc : 0 < ℓ p := mul_pos hn (hϑ p)
  have hw (u : ℝ) (hu : ℓ p ≤ u) : 0 < w u := Real.rpow_pos_of_pos (hc.trans_le hu) _
  have hm : MonotoneOn w (Ici (ℓ p)) :=
    fun _ ha _ _ hab ↦ Real.rpow_le_rpow (hc.le.trans ha) hab (zero_le_one.trans hα.le)
  have hC : ContDiffOn ℝ 1 w (Ici (ℓ p)) :=
    contDiffOn_id.rpow_const_of_ne fun _ hu ↦ (hc.trans_le hu).ne'
  have hd := tendsto_skeleton_time_of_finite_range (hG := g) (ρ := ρ)
    hw hm hp hχ hdiv (Set.toFinite _)
  have hi (a b : V) : IntervalIntegrable (f a b) volume 0 (n * T) :=
    intervalIntegrable_bracketIntegrand hconn hw hp hχ hC hd a b (mul_nonneg hn.le hT)
  have hF : (∫ u in (0 : ℝ)..n * T, F u) = B i ρ + B j ρ - B i j := by
    unfold F
    rw [intervalIntegral.integral_sub ((hi i ρ).add (hi j ρ)) (hi i j),
      intervalIntegral.integral_add (hi i ρ) (hi j ρ)]
  have hD : D ^ 2 * n ^ (-3 * α) * n = 1 := by
    unfold D
    rw [← Real.rpow_add hn, ← Real.rpow_mul_natCast hn.le, ← Real.rpow_add hn,
      show ((α + 1) / 2 + (α - 1)) * (↑(2 : ℕ) : ℝ) + -3 * α = -1 by push_cast; ring,
      Real.rpow_neg_one, inv_mul_cancel₀ hn.ne']
  calc
    _ = ∫ s in (0 : ℝ)..T, (D ^ 2 * n / 2) * F (n * s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hT] at hs
      let u := n * s
      let z (v : V) := L v u / n
      have hu : 0 ≤ u := mul_nonneg hn.le hs.1
      have hz (v : V) : 0 < z v :=
        div_pos ((mul_pos hn (hϑ v)).trans_le
          (localTime_mem_Icc (hG := g) (ρ := ρ) hw hp hχ v hu).1) hn
      have he (a b : V) :
          f a b u = n ^ (-3 * α) * bracketAtVertex G w a b (X u) z := by
        have h := bracketAtVertex_mul_rpow hconn hz hn α a b (X u)
        simp only [z, mul_div_cancel₀ _ hn.ne'] at h
        exact h
      have hscale : F u = n ^ (-3 * α) * (2 * mixedBracket G α i j ρ (X u) z) := by
        rw [two_mul_mixedBracket]
        unfold F
        rw [he, he, he, mul_sub, mul_add]
      change mixedBracket G α i j ρ (X u) z = D ^ 2 * n / 2 * F u
      rw [hscale]
      calc
        _ = (D ^ 2 * n ^ (-3 * α) * n) * mixedBracket G α i j ρ (X u) z := by rw [hD, one_mul]
        _ = _ := by ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left F hn.ne',
        mul_zero, smul_eq_mul, hF]
      field_simp

end NonlinearVRJP
