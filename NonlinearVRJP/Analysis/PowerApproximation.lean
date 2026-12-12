/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.PowerOccupation
public import NonlinearVRJP.Analysis.PowerPotential
public import NonlinearVRJP.Poisson.BracketProcess
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Martingale approximation for the transformed local times

For Theorem 1.3 (`paper/main.tex`, lines 2251–2268) we keep the original
time parameter in the martingale from Proposition 5.1. We evaluate it
at nt and multiply by the scale n ^ ((α + 1) / 2) times n ^ (α − 1).
We bound the approximation error and the predictable quadratic variation
of this rescaled martingale uniformly in n and in the choice of vertex.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

open Poisson

private lemma power_scales {n : ℝ} (hn : 0 < n) (α : ℝ) :
    let r := n ^ ((α + 1) / 2)
    let D := r * n ^ (α - 1)
    r * D * n ^ (-2 * α) = 1 ∧ D ^ 2 * n ^ (-3 * α) * n = 1 := by
  dsimp only
  constructor
  · rw [← Real.rpow_add hn, ← Real.rpow_add hn, ← Real.rpow_add hn,
      show (α + 1) / 2 + ((α + 1) / 2 + (α - 1)) + -2 * α = 0 by ring, Real.rpow_zero]
  · rw [← Real.rpow_add hn, ← Real.rpow_mul_natCast hn.le, ← Real.rpow_add hn,
      show ((α + 1) / 2 + (α - 1)) * (↑(2 : ℕ) : ℝ) + -3 * α = -1 by push_cast; ring,
      Real.rpow_neg_one, inv_mul_cancel₀ hn.ne']

private lemma integral_power_bound {K n T t p : ℝ} (hK : 0 ≤ K) (hn : 0 < n)
    (ht : t ∈ Icc 0 (n * T)) {f : ℝ → ℝ}
    (h : ∀ u ∈ Icc 0 (n * T), |f u| ≤ K * n ^ p) :
    |∫ u in (0 : ℝ)..t, f u| ≤ K * n ^ p * (n * T) := by
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ K * n ^ p * |t - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      rw [uIoc_of_le ht.1]
      intro u hu
      rw [Real.norm_eq_abs]
      exact h u ⟨hu.1.le, hu.2.trans ht.2⟩
    _ ≤ _ := by rw [sub_zero, abs_of_nonneg ht.1]; exact mul_le_mul_of_nonneg_left ht.2 (by positivity)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [G.LocallyFinite] [DecidableRel G.Adj]

/-- The same bound works on all regular clock paths. We write r for
the scale in line 2251 and D for the multiplier of the martingale at
the original time nt. -/
theorem exists_power_approximation (hconn : G.Connected)
    (g : ∀ v, (G.neighborSet v).Nonempty) {ϑ : V → ℝ} (hϑ : ∀ i, 0 < ϑ i)
    {α T : ℝ} (hα : 1 < α) (hT : 0 ≤ T) :
    ∃ C > (0 : ℝ), ∀ (ρ : V) (χ : G.Dart → ℕ → ℝ), (∀ e k, 0 ≤ χ e k) →
      (∀ e, ¬ BddAbove (Set.range fun m ↦ ∑ k ∈ Finset.range m, χ e k)) →
      ∀ n c : ℝ, 0 < n → 0 < c → (∀ v, c ≤ n * ϑ v) → ∀ i, ∀ t ∈ Icc 0 T,
      let w := fun u : ℝ ↦ u ^ α
      let ℓ := fun v ↦ n * ϑ v
      let L := localTime g w ℓ ρ χ
      let r := n ^ ((α + 1) / 2)
      let D := r * n ^ (α - 1)
      let Z := fluctuationDifference α r ρ (fun v ↦ L v (n * t) / n) ϑ
      |Z i - D * compensatedPhi g c w ℓ ρ χ i ρ (n * t)| ≤ C / r ∧
        D ^ 2 * |∫ u in (0 : ℝ)..(n * t), bracketIntegrand g w ℓ ρ χ i ρ u| ≤ C := by
  obtain ⟨K, hK, hpot⟩ := exists_bound_powerPotential hconn hϑ α T
  refine ⟨K * T + K + K + 1, by positivity, ?_⟩
  intro ρ χ hχ hdiv n c hn hc hmin i t ht w ℓ L r D Z
  let X := position g w ℓ ρ χ
  have hw (s : ℝ) (hs : c ≤ s) : 0 < w s := Real.rpow_pos_of_pos (hc.trans_le hs) _
  have hb (u : ℝ) (hu : u ∈ Icc 0 (n * T)) :
      |phiAt G (fun v ↦ w (L v u)) i ρ (X u)| ≤ K * n ^ (-2 * α) ∧
      |bracketIntegrand g w ℓ ρ χ i ρ u| ≤ K * n ^ (-3 * α) ∧
      |phiPartial G c w i ρ (X u) (fun v ↦ L v u)| ≤ K * n ^ (-2 * α - 1) := by
    let x := fun v ↦ L v u / n
    have hx (v) := localTime_mem_Icc (hG := g) (ρ := ρ) hw hmin hχ v hu.1
    have hbox : x ∈ Icc ϑ (fun v ↦ ϑ v + T) := by
      refine ⟨fun v ↦ (le_div_iff₀' hn).mpr (hx v).1, fun v ↦ (div_le_iff₀' hn).mpr ?_⟩
      rw [mul_add]
      exact (hx v).2.trans (add_le_add le_rfl hu.2)
    have he (v) : n * x v = L v u := mul_div_cancel₀ _ hn.ne'
    have h := hpot i ρ (X u) x hbox n hn
    simp only [he] at h
    exact ⟨h.1, h.2.1, h.2.2 c ((hmin _).trans (hx _).1)⟩
  have ht' : n * t ∈ Icc 0 (n * T) :=
    ⟨mul_nonneg hn.le ht.1, mul_le_mul_of_nonneg_left ht.2 hn.le⟩
  have hr : 0 < r := Real.rpow_pos_of_pos hn _
  have hD : 0 < D := mul_pos hr (Real.rpow_pos_of_pos hn _)
  have h₁ : r * D * n ^ (-2 * α) = 1 := (power_scales hn α).1
  have h₂ : D ^ 2 * n ^ (-3 * α) * n = 1 := (power_scales hn α).2
  constructor
  · have ha : |phiDrift g c w ℓ ρ χ i ρ (n * t)| ≤ K * T * n ^ (-2 * α) := by
      refine (integral_power_bound hK hn ht' (fun u hu ↦ (hb u hu).2.2)).trans_eq ?_
      rw [Real.rpow_sub_one hn.ne']
      field_simp
    have hi := (hpot i ρ ρ ϑ ⟨le_rfl, fun _ ↦ le_add_of_nonneg_right hT⟩ n hn).1
    have he : Z i - D * compensatedPhi g c w ℓ ρ χ i ρ (n * t) =
        D * (phiDrift g c w ℓ ρ χ i ρ (n * t) -
          phiAt G (fun v ↦ w (L v (n * t))) i ρ (X (n * t)) + phiAt G (fun v ↦ w (ℓ v)) i ρ ρ) := by
      unfold Z
      rw [fluctuationDifference_eq_compensatedPhi hconn g hα ρ hχ hdiv hn hc hmin r i ht.1]
      unfold D
      ring
    rw [he, abs_mul, abs_of_pos hD, le_div_iff₀ hr]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ha
        (hb _ ht').1)) hi)) hD.le) hr.le).trans ?_
    calc
      _ = (K * T + K + K) * (r * D * n ^ (-2 * α)) := by ring
      _ ≤ _ := by rw [h₁, mul_one]; exact le_add_of_nonneg_right zero_le_one
  · refine (mul_le_mul_of_nonneg_left (integral_power_bound hK hn ht'
      (fun u hu ↦ (hb u hu).2.1)) (sq_nonneg D)).trans ?_
    calc
      _ = K * T * (D ^ 2 * n ^ (-3 * α) * n) := by ring
      _ ≤ _ := by rw [h₂, mul_one]; linarith

end NonlinearVRJP
