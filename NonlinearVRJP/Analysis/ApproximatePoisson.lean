/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.Basic
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Field

/-!
# Uniform approximation of the Poisson equation on short time intervals

For the averaging estimate in `paper/main.tex`, lines 2205–2229, we fix a
column of the Poisson equation on each short time interval. By compactness
we can take the same upper bound on the columns and the same positive radius
throughout the box of possible rescaled local times.
-/

public section

noncomputable section

open SimpleGraph Filter Topology Finset

namespace NonlinearVRJP.Poisson

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem eventually_approximate_poisson (hconn : G.Connected)
    {x : V → ℝ} (hx : ∀ i, 0 < x i) (α : ℝ) (j : V) {η : ℝ} (hη : 0 < η) :
    ∃ q : V → ℝ, ∀ᶠ p : (V → ℝ) × (V → ℝ) in 𝓝 (x, x), ∀ i,
      |gen G (fun k ↦ p.1 k ^ α) q i -
        ((if i = j then 1 else 0) - p.2 j ^ α / ∑ u, p.2 u ^ α)| < η := by
  have : Nonempty V := ⟨j⟩
  have hr (i) := Real.rpow_pos_of_pos (hx i) α
  let q := fun i ↦ poissonQ hconn (r := fun k ↦ x k ^ α) hr i j
  refine ⟨q, Filter.eventually_all.mpr fun i ↦ ?_⟩
  have hl (k : V) : ContinuousAt (fun p : (V → ℝ) × (V → ℝ) ↦ p.1 k ^ α) (x, x) :=
    ((continuous_apply k).comp continuous_fst).continuousAt.rpow_const (Or.inl (hx k).ne')
  have hr' (k : V) : ContinuousAt (fun p : (V → ℝ) × (V → ℝ) ↦ p.2 k ^ α) (x, x) :=
    ((continuous_apply k).comp continuous_snd).continuousAt.rpow_const (Or.inl (hx k).ne')
  have hgen : ContinuousAt (fun p : (V → ℝ) × (V → ℝ) ↦
      gen G (fun k ↦ p.1 k ^ α) q i) (x, x) := by
    unfold ContinuousAt gen
    exact tendsto_finsetSum _ fun k _ ↦ (hl k).mul continuousAt_const
  have hsum : ContinuousAt (fun p : (V → ℝ) × (V → ℝ) ↦ ∑ u, p.2 u ^ α) (x, x) := by
    unfold ContinuousAt
    exact tendsto_finsetSum _ fun k _ ↦ hr' k
  have hpos : 0 < ∑ u, x u ^ α := sum_pos (fun u _ ↦ hr u) univ_nonempty
  have hpi := (hr' j).div hsum hpos.ne'
  refine (hgen.sub (continuousAt_const.sub hpi)).abs.eventually_lt continuousAt_const ?_
  simpa only [Pi.sub_apply, Pi.div_apply, q, gen_poissonQ, invariant, sub_self, abs_zero] using hη

/-- A uniformly bounded test function for the generator at every point `z`
sufficiently close to `x`. The stationary weight is evaluated at `x`. -/
theorem exists_approximate_poisson (hconn : G.Connected) {ϑ : V → ℝ} (hϑ : ∀ i, 0 < ϑ i)
    (α T : ℝ) (j : V) {η : ℝ} (hη : 0 < η) :
    ∃ B > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ Set.Icc ϑ (fun i ↦ ϑ i + T),
      ∃ q : V → ℝ, (∀ i, |q i| ≤ B) ∧
      ∀ z : V → ℝ, dist z x ≤ δ → ∀ i, |gen G (fun k ↦ z k ^ α) q i -
        ((if i = j then 1 else 0) - x j ^ α / ∑ u, x u ^ α)| ≤ η := by
  have : Nonempty V := ⟨j⟩
  let K := Set.Icc ϑ (fun i ↦ ϑ i + T)
  refine IsCompact.induction_on (s := K) isCompact_Icc (p := fun s ↦
    ∃ B > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ s, ∃ q : V → ℝ, (∀ i, |q i| ≤ B) ∧
      ∀ z : V → ℝ, dist z x ≤ δ → ∀ i, |gen G (fun k ↦ z k ^ α) q i -
        ((if i = j then 1 else 0) - x j ^ α / ∑ u, x u ^ α)| ≤ η) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, 1, one_pos, fun _ hx ↦ False.elim hx⟩
  · rintro s t hst ⟨B, hB, δ, hδ, h⟩
    exact ⟨B, hB, δ, hδ, fun x hx ↦ h x (hst hx)⟩
  · rintro s t ⟨B, hB, δ, hδ, hs⟩ ⟨B', hB', δ', hδ', ht⟩
    refine ⟨max B B', hB.trans_le (le_max_left _ _), min δ δ', lt_min hδ hδ', ?_⟩
    rintro x (hx | hx)
    · obtain ⟨q, hq, h⟩ := hs x hx
      exact ⟨q, fun i ↦ (hq i).trans (le_max_left _ _), fun z hz ↦ h z (le_min_iff.mp hz).1⟩
    · obtain ⟨q, hq, h⟩ := ht x hx
      exact ⟨q, fun i ↦ (hq i).trans (le_max_right _ _), fun z hz ↦ h z (le_min_iff.mp hz).2⟩
  · intro x hx
    have xpos : ∀ i, 0 < x i := fun i ↦ (hϑ i).trans_le (hx.1 i)
    obtain ⟨q, hq⟩ := eventually_approximate_poisson hconn xpos α j hη
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp hq
    obtain ⟨m, hm⟩ := Finite.exists_max fun i ↦ |q i|
    refine ⟨Metric.ball x (r / 2), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (half_pos hr)),
      |q m| + 1, by positivity, r / 2, half_pos hr, ?_⟩
    intro y hy
    refine ⟨q, fun i ↦ (hm i).trans (le_add_of_nonneg_right zero_le_one), ?_⟩
    intro z hz i
    have hy' := Metric.mem_ball.mp hy
    have hd : dist (z, y) (x, x) < r := by
      rw [Prod.dist_eq]
      exact max_lt ((dist_triangle z y x).trans_lt (by linarith)) (by simpa using hy'.trans (half_lt_self hr))
    exact (h hd i).le

omit [DecidableEq V] in
private theorem sum_dart_eq_sum_neighbor (f : G.Dart → ℝ) :
    ∑ e : G.Dart, f e =
      ∑ i, ∑ u : G.neighborSet i, f ⟨(i, u), u.2⟩ := by
  let e : (Σ i, G.neighborSet i) ≃ G.Dart :=
    ⟨fun a ↦ ⟨(a.1, a.2), a.2.2⟩, fun d ↦ ⟨d.fst, d.snd, d.adj⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Equiv.sum_comp e f, Fintype.sum_sigma]
  rfl

omit [DecidableEq V] in
private theorem sum_neighbour_le {x y : V → ℝ} (hxy : x ≤ y) {r : ℝ} (hd : dist y x ≤ r)
    (α : ℝ) (D : G.Dart → ℝ) (hD : ∀ e, x e.snd ^ α * (y e.fst - x e.fst) ≤ D e ∧
      D e ≤ y e.snd ^ α * (y e.fst - x e.fst))
    (q : V → ℝ) (i : V) {a : ℝ} (h : ∀ z : V → ℝ, dist z x ≤ r →
      gen G (fun k ↦ z k ^ α) q i ≤ a) :
    (∑ u : G.neighborSet i, D ⟨(i, u), u.2⟩ * (q u - q i)) ≤ (y i - x i) * a := by
  let z := fun u ↦ if 0 ≤ q u - q i then y u else x u
  have hr := dist_nonneg.trans hd
  have hz : dist z x ≤ r := by
    apply (dist_pi_le_iff hr).mpr
    intro u
    dsimp only [z]
    split
    · exact (dist_le_pi_dist y x u).trans hd
    · simpa using hr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h z hz) (sub_nonneg.mpr (hxy i)))
  rw [gen, Finset.sum_subtype (p := fun u ↦ u ∈ G.neighborSet i)
    _ (fun u ↦ G.mem_neighborFinset i u), Finset.mul_sum]
  refine sum_le_sum fun u _ ↦ ?_
  rw [← mul_assoc, mul_comm (y i - x i)]
  dsimp only [z]
  split
  · exact mul_le_mul_of_nonneg_right (hD ⟨(i, u), u.2⟩).2 (by assumption)
  · exact mul_le_mul_of_nonpos_right (hD ⟨(i, u), u.2⟩).1 (le_of_not_ge (by assumption))

omit [DecidableEq V] in
private theorem abs_sum_neighbour_sub_le {x y : V → ℝ} (hxy : x ≤ y) {r : ℝ}
    (hd : dist y x ≤ r) (α : ℝ) (D : G.Dart → ℝ)
    (hD : ∀ e, x e.snd ^ α * (y e.fst - x e.fst) ≤ D e ∧
      D e ≤ y e.snd ^ α * (y e.fst - x e.fst))
    (q : V → ℝ) (i : V) {a η : ℝ} (h : ∀ z : V → ℝ, dist z x ≤ r →
      |gen G (fun k ↦ z k ^ α) q i - a| ≤ η) :
    |(∑ u : G.neighborSet i, D ⟨(i, u), u.2⟩ * (q u - q i)) - (y i - x i) * a| ≤
      η * (y i - x i) := by
  have hup := sum_neighbour_le hxy hd α D hD q i (a := a + η)
    fun z hz ↦ by linarith only [(abs_le.mp (h z hz)).2]
  have hlo := sum_neighbour_le hxy hd α D hD (-q) i (a := η - a) fun z hz ↦ by
    have hneg := gen_smul (G := G) (fun k ↦ z k ^ α) (-1) q i
    rw [neg_one_smul, neg_one_mul] at hneg
    rw [hneg]
    linarith only [(abs_le.mp (h z hz)).1]
  have hneg : (∑ u : G.neighborSet i, D ⟨(i, u), u.2⟩ * ((-q) u - (-q) i)) =
      -(∑ u : G.neighborSet i, D ⟨(i, u), u.2⟩ * (q u - q i)) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun u _ ↦ by simp only [Pi.neg_apply]; ring
  rw [hneg] at hlo
  exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hup]⟩

omit [DecidableEq V] in
private theorem abs_sum_dart_le {D : G.Dart → ℝ} {δ B : ℝ} (hB : 0 < B)
    (h : ∀ q : V → ℝ, (∀ i, |q i| ≤ 1) → |∑ e : G.Dart, D e * (q e.snd - q e.fst)| ≤ δ)
    (q : V → ℝ) (hq : ∀ i, |q i| ≤ B) :
    |∑ e : G.Dart, D e * (q e.snd - q e.fst)| ≤ B * δ := by
  have hq' : ∀ i, |q i / B| ≤ 1 := by
    intro i
    rw [abs_div, abs_of_pos hB, div_le_one hB]
    exact hq i
  have hscale := h (fun i ↦ q i / B) hq'
  simp only [← sub_div, ← mul_div_assoc, ← sum_div, abs_div, abs_of_pos hB] at hscale
  rw [mul_comm]
  exact (div_le_iff₀ hB).mp hscale

/-- A deterministic short-interval averaging estimate. Here `x` and `y` are the
initial and final local times on an interval, and `D e` is the integrated rate
along the directed edge `e`. For the upper bound we evaluate the generator at
`y u` when `q u - q i ≥ 0`, and at `x u` otherwise. For the lower bound we
apply the same argument to `-q`. -/
theorem exists_interval_estimate (hconn : G.Connected) {ϑ : V → ℝ} (hϑ : ∀ i, 0 < ϑ i)
    (α T : ℝ) (j : V) {η : ℝ} (hη : 0 < η) :
    ∃ B > (0 : ℝ), ∃ r > (0 : ℝ), ∀ x ∈ Set.Icc ϑ (fun i ↦ ϑ i + T),
    ∀ y ∈ Set.Icc ϑ (fun i ↦ ϑ i + T), x ≤ y → dist y x ≤ r →
    ∀ D : G.Dart → ℝ, (∀ e, x e.snd ^ α * (y e.fst - x e.fst) ≤ D e ∧
      D e ≤ y e.snd ^ α * (y e.fst - x e.fst)) →
    ∀ δ : ℝ, 0 ≤ δ → (∀ q : V → ℝ, (∀ i, |q i| ≤ 1) →
      |∑ e : G.Dart, D e * (q e.snd - q e.fst)| ≤ δ) →
    |y j - x j - (∑ i, (y i - x i)) * (x j ^ α / ∑ u, x u ^ α)| ≤
      B * δ + η * (∑ i, (y i - x i)) := by
  obtain ⟨B, hB, r, hr, h⟩ := exists_approximate_poisson hconn hϑ α T j hη
  refine ⟨B, hB, r, hr, ?_⟩
  intro x hx y _ hxy hd D hD δ _ hδ
  obtain ⟨q, hq, happrox⟩ := h x hx
  let a := fun i : V ↦ (if i = j then (1 : ℝ) else 0) - x j ^ α / ∑ u, x u ^ α
  let S := fun i : V ↦ ∑ u : G.neighborSet i, D ⟨(i, u), u.2⟩ * (q u - q i)
  have hsum : |∑ i, S i - ∑ i, (y i - x i) * a i| ≤ η * (∑ i, (y i - x i)) := by
    rw [← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
    exact abs_sum_neighbour_sub_le hxy hd α D hD q i (fun z hz ↦ happrox z hz i)
  have hS : |∑ i, S i| ≤ B * δ := by
    have ht := abs_sum_dart_le hB hδ q hq
    rw [sum_dart_eq_sum_neighbor] at ht
    exact ht
  have hid : (∑ i, (y i - x i) * a i) =
      y j - x j - (∑ i, (y i - x i)) * (x j ^ α / ∑ u, x u ^ α) := by
    rw [sum_mul]
    simp only [a, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ite_true]
  rw [← hid]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hsum).2, (abs_le.mp hS).1],
    by linarith only [(abs_le.mp hsum).1, (abs_le.mp hS).2]⟩

end NonlinearVRJP.Poisson
