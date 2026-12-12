/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.PairValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.BigOperators.Field

/-!
# The Poisson solution for power reinforcement

For the martingale approximation and its bracket in `paper/main.tex`,
lines 2254–2268, we compare the Poisson solutions at x and n x.
We first rescale the Dirichlet problem and then differentiate with
respect to the local time at the current vertex. On a box containing the compact set of
lines 2202–2203 we bound all three quantities uniformly in the vertices.
-/

public section

open Set Filter Topology Finset

namespace NonlinearVRJP

open Poisson

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] (hconn : G.Connected)

include hconn

/-- The Poisson solution is homogeneous of degree −2 in the rates. -/
theorem phiAt_mul_rates {r : V → ℝ} (hr : ∀ v, 0 < r v) {a : ℝ} (ha : 0 < a)
    (i j k : V) :
    phiAt G (fun v ↦ a * r v) i j k = (a ^ 2)⁻¹ * phiAt G r i j k := by
  let s := fun v ↦ a * r v
  have hs : ∀ v, 0 < s v := fun v ↦ mul_pos ha (hr v)
  have hi (v : V) : invariant s v = invariant r v := by
    simp only [invariant, s, ← mul_sum, mul_div_mul_left _ _ ha.ne']
  have hh (v u : V) : hit hconn hs v u = hit hconn hr v u / a := by
    let f := fun b ↦ hit hconn hs v b * a - hit hconn hr v b
    have hf : f = 0 := by
      refine eq_zero_of_gen_eq_zero hconn hr (j := v) (by simp [f, hit_self]) ?_
      intro b hb
      calc
        _ = gen G s (hit hconn hs v) b - gen G r (hit hconn hr v) b := by
          simp only [gen, ← sum_sub_distrib, s, f]
          exact sum_congr rfl fun h _ ↦ by ring
        _ = 0 := by rw [gen_hit hconn hs v b hb, gen_hit hconn hr v b hb, sub_self]
    exact (eq_div_iff ha.ne').mpr (sub_eq_zero.mp (congrFun hf u))
  have hq (v : V) : poissonQ hconn hs k v = poissonQ hconn hr k v / a := by
    simp only [poissonQ, hi, hh, ← mul_div_assoc, ← sum_div, ← sub_div]
  rw [phiAt_eq_phi hconn hs, phiAt_eq_phi hconn hr, phi, phi, hq, hq]
  simp only [s]
  ring

variable {x : V → ℝ} {n : ℝ}

/-- We multiply the local times by n before evaluating the power rates. -/
theorem phiAt_mul_rpow (hx : ∀ v, 0 < x v) (hn : 0 < n) (α : ℝ) (i j k : V) :
    phiAt G (fun v ↦ (n * x v) ^ α) i j k =
      n ^ (-2 * α) * phiAt G (fun v ↦ x v ^ α) i j k := by
  simp only [Real.mul_rpow hn.le (hx _).le]
  rw [phiAt_mul_rates hconn (fun v ↦ Real.rpow_pos_of_pos (hx v) α)
    (Real.rpow_pos_of_pos hn α), neg_mul, Real.rpow_neg hn.le, mul_comm (2 : ℝ) α,
    Real.rpow_mul hn.le, Real.rpow_two]

/-- We allow different lower endpoints c and d for the two derivatives.
At positive local times both agree with the ordinary derivative. -/
theorem phiPartial_mul_rpow (hx : ∀ v, 0 < x v) (hn : 0 < n) (α : ℝ) (i j k : V)
    {c d : ℝ} (hc : c ≤ n * x k) (hd : d ≤ x k) :
    phiPartial G c (fun t ↦ t ^ α) i j k (fun v ↦ n * x v) =
      n ^ (-2 * α - 1) * phiPartial G d (fun t ↦ t ^ α) i j k x := by
  let R := fun t : ℝ ↦ Function.update (fun v ↦ x v ^ α) k (t ^ α)
  let f := fun t ↦ phiAt G (R t) i j k
  let g := fun t : ℝ ↦ phiAt G (Function.update (fun v ↦ (n * x v) ^ α) k (t ^ α)) i j k
  have hR : DifferentiableAt ℝ R (x k) := by
    refine differentiableAt_pi.mpr fun v ↦ ?_
    by_cases hv : v = k
    · simp only [R, hv, Function.update_self]
      exact (Real.hasDerivAt_rpow_const (Or.inl (hx k).ne')).differentiableAt
    · simp only [R, Function.update_of_ne hv]
      exact differentiableAt_const _
  have hf : DifferentiableAt ℝ f (x k) := by
    have hp : ∀ v, 0 < R (x k) v := by
      simpa [R] using (fun v ↦ Real.rpow_pos_of_pos (hx v) α)
    exact ((contDiffAt_phiAt hconn hp i j k).differentiableAt one_ne_zero).comp (x k) hR
  have hg : HasDerivAt g (n ^ (-2 * α) * (deriv f (x k) * (1 / n))) (n * x k) := by
    refine ((hf.hasDerivAt.comp_of_eq (n * x k)
      ((hasDerivAt_id' (n * x k)).div_const n)
      (mul_div_cancel_left₀ (x k) hn.ne').symm).const_mul _).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (mul_pos hn (hx k))] with t ht
    let z := Function.update x k (t / n)
    have hz : ∀ v, 0 < z v := updated_rate_pos hx k (div_pos ht hn)
    have he : (fun v ↦ z v ^ α) = R (t / n) := by
      ext v
      by_cases hv : v = k <;> simp [R, z, hv]
    have he' : (fun v ↦ (n * z v) ^ α) =
        Function.update (fun v ↦ (n * x v) ^ α) k (t ^ α) := by
      ext v
      by_cases hv : v = k <;> simp [z, hv, mul_div_cancel₀ _ hn.ne']
    simpa only [g, f, Function.comp_apply, he, he'] using phiAt_mul_rpow hconn hz hn α i j k
  change derivWithin g (Ici c) (n * x k) = n ^ (-2 * α - 1) * derivWithin f (Ici d) (x k)
  rw [hg.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici c _ hc),
    hf.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici d _ hd),
    Real.rpow_sub_one hn.ne']
  ring

variable [G.LocallyFinite]

/-- The rate of the quadratic variation has degree −3α in the local times. -/
theorem bracketAtVertex_mul_rpow (hx : ∀ v, 0 < x v) (hn : 0 < n) (α : ℝ) (i j k : V) :
    bracketAtVertex G (fun t ↦ t ^ α) i j k (fun v ↦ n * x v) =
      n ^ (-3 * α) * bracketAtVertex G (fun t ↦ t ^ α) i j k x := by
  have he : n ^ (-3 * α) = n ^ α * (n ^ (-2 * α)) ^ 2 := by
    rw [show -3 * α = α + (-2 * α + -2 * α) by ring, Real.rpow_add hn,
      Real.rpow_add hn, sq]
  dsimp only [bracketAtVertex]
  rw [mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [phiAt_mul_rpow hconn hx hn, phiAt_mul_rpow hconn hx hn,
    Real.mul_rpow hn.le (hx a).le, he]
  ring

omit hconn [DecidableEq V] in
private lemma bound_on_box {ϑ : V → ℝ} {d : ℝ} (hd : ∀ v, d ≤ ϑ v) (T : ℝ)
    (f : V → V → V → (V → ℝ) → ℝ)
    (hf : ∀ i j k, ContinuousOn (f i j k) {z | ∀ v, d ≤ z v}) :
    ∃ C ≥ 0, ∀ i j k z, z ∈ Icc ϑ (fun v ↦ ϑ v + T) → |f i j k z| ≤ C := by
  let F := fun z (q : V × V × V) ↦ f q.1 q.2.1 q.2.2 z
  have hF : ContinuousOn F (Icc ϑ (fun v ↦ ϑ v + T)) :=
    continuousOn_pi.mpr fun q ↦ (hf q.1 q.2.1 q.2.2).mono fun z hz v ↦ (hd v).trans (hz.1 v)
  obtain ⟨C, h⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  refine ⟨max C 0, le_max_right _ _, fun i j k z hz ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (F z) (i, j, k)).trans ((h z hz).trans (le_max_left _ _))

/-- Uniform bounds for the Poisson solution, the bracket rate and the
local time derivative. One constant works for every pair of vertices,
every current vertex, every positive scale n and every admissible
lower endpoint c in the definition of the derivative. -/
theorem exists_bound_powerPotential {ϑ : V → ℝ} (hϑ : ∀ v, 0 < ϑ v) (α T : ℝ) :
    ∃ K ≥ 0, ∀ i j k x, x ∈ Icc ϑ (fun v ↦ ϑ v + T) → ∀ n : ℝ, 0 < n →
      |phiAt G (fun v ↦ (n * x v) ^ α) i j k| ≤ K * n ^ (-2 * α) ∧
      |bracketAtVertex G (fun t ↦ t ^ α) i j k (fun v ↦ n * x v)| ≤ K * n ^ (-3 * α) ∧
      ∀ c : ℝ, c ≤ n * x k →
        |phiPartial G c (fun t ↦ t ^ α) i j k (fun v ↦ n * x v)| ≤ K * n ^ (-2 * α - 1) := by
  have hV := hconn.nonempty
  obtain ⟨u, hu⟩ := Finite.exists_min ϑ
  let w := fun t : ℝ ↦ t ^ α
  have hw : ∀ t, ϑ u ≤ t → 0 < w t :=
    fun _ ht ↦ Real.rpow_pos_of_pos ((hϑ u).trans_le ht) α
  have hC : ContDiffOn ℝ 1 w (Ici (ϑ u)) :=
    contDiffOn_id.rpow_const_of_ne fun _ ht ↦ ((hϑ u).trans_le ht).ne'
  obtain ⟨A, hA, ha⟩ := bound_on_box hu T
    (fun i j k z ↦ phiAt G (fun v ↦ w (z v)) i j k)
    (fun i j k ↦ (contDiffOn_phiAt hconn hw hC i j k).continuousOn)
  obtain ⟨B, hB, hb⟩ := bound_on_box hu T (bracketAtVertex G w)
    (continuousOn_bracketAtVertex hconn hw hC)
  obtain ⟨D, hD, hd⟩ := bound_on_box hu T (phiPartial G (ϑ u) w)
    (continuousOn_phiPartial hconn hw hC)
  refine ⟨A + B + D, by positivity, ?_⟩
  intro i j k z hz m hm
  have hp (v) : 0 < z v := (hϑ v).trans_le (hz.1 v)
  have aux {b e : ℝ} (h : |b| ≤ A + B + D) : |m ^ e * b| ≤ (A + B + D) * m ^ e := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hm _), mul_comm]
    exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hm.le _)
  rw [phiAt_mul_rpow hconn hp hm, bracketAtVertex_mul_rpow hconn hp hm]
  refine ⟨aux ((ha i j k z hz).trans ?_), aux ((hb i j k z hz).trans ?_), ?_⟩
  · exact (le_add_of_nonneg_right hB).trans (le_add_of_nonneg_right hD)
  · exact (le_add_of_nonneg_left hA).trans (le_add_of_nonneg_right hD)
  intro c hc
  rw [phiPartial_mul_rpow hconn hp hm α i j k hc ((hu k).trans (hz.1 k))]
  exact aux ((hd i j k z hz).trans (le_add_of_nonneg_left (add_nonneg hA hB)))

end NonlinearVRJP
